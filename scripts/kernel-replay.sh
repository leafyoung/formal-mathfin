#!/usr/bin/env bash
# Read NUL-delimited tracked Lean paths, inside lake env. Each module gets its own checker.
# REPLAY_JOBS checkers run at once (default 1). Most need under 1 GB of their own, one needs 5 GB.
# A module may take ten minutes: checkers share the processors, and the heaviest module, which takes
# two minutes on a good day, went past a limit of three on main (2027-01-01).
set -euo pipefail

modules=()
index=0
while IFS= read -r -d '' path; do
  case "$path" in
    MathFinLib/AxiomAudit.lean|MathFinLib/AxiomAuditGen.lean|MathFinLib/Blueprint.lean) continue ;;
    MathFinLib/*.lean) ;;
    *) continue ;;
  esac
  index=$((index + 1))
  if (( index % ${SHARDS:-1} == ${SHARD:-0} )); then
    module=${path%.lean}
    modules+=("${module//\//.}")
  fi
done
total=${#modules[@]}
echo "shard ${SHARD:-0}/${SHARDS:-1}: checking $total modules"
if [[ -n ${REPLAY_RECEIPT:-} ]]; then
  : > "$REPLAY_RECEIPT"
  if (( !total )); then
    echo "::error::empty replay shard"
    exit 1
  fi
fi

logs=$(mktemp -d)
trap 'rm -rf "$logs"' EXIT

# Accept one module. Its log is printed by the parent, so that two checkers never share a line.
replay() {
  local module=$1 start=$SECONDS output status
  if output=$(MATHFINLIB_REPLAY_MODULE="$module" timeout --kill-after=10s 10m \
      lean scripts/replay-module.lean < /dev/null) && [[ "$output" == "Kernel accepted $module" ]]; then
    echo "$module ok in $((SECONDS - start))s"
  else
    status=$?
    printf '%s\n' "$output"
    echo "::error::$module failed kernel replay (exit $status, $((SECONDS - start))s)"
    return 1
  fi
}

declare -A running=()
failed=()
finished=0
collect() {
  local pid module accepted=1
  wait -n -p pid "${!running[@]}" || accepted=0
  module=${running[$pid]}
  unset "running[$pid]"
  finished=$((finished + 1))
  echo "::group::$module ($finished/$total)"
  cat "$logs/$module"
  echo "::endgroup::"
  if (( !accepted )); then
    failed+=("$module")
  elif [[ -n ${REPLAY_RECEIPT:-} ]]; then
    printf '%s\n' "$module" >> "$REPLAY_RECEIPT"
  fi
}

for module in "${modules[@]}"; do
  if (( ${#running[@]} >= ${REPLAY_JOBS:-1} )); then collect; fi
  replay "$module" > "$logs/$module" 2>&1 &
  running[$!]=$module
done
while (( ${#running[@]} )); do collect; done

if (( ${#failed[@]} )); then
  printf 'Failed kernel replay: %s\n' "${failed[@]}"
  exit 1
fi
(( finished == total ))
echo "shard ${SHARD:-0}: $total modules replayed"
