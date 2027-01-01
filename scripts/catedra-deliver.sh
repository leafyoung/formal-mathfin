#!/usr/bin/env bash
# Run only from the pristine dispatch checkout. T is the downloaded chair handoff,
# never a source of programs, git configuration, target names or credentials.
set -euo pipefail
: "${CHAIR:?}" "${TARGET:?}" "${MODEL:?}" "${RUN_URL:?}" "${T:?}" "${GITHUB_SHA:?}" "${RUNNER_TEMP:?}"
ISSUE="${ISSUE:-}"
LOG=docs/research-problems/attempts.jsonl
[[ $(git rev-parse HEAD) == "$GITHUB_SHA" && -z $(git status --porcelain) ]]
for f in result.json catedra-report.json catedra-comment.md; do
  [[ ! -L "$T/$f" && ( ! -e "$T/$f" || -f "$T/$f" ) ]]
done
if ! python3 -B -m tools.verify.catedra ending "$T/result.json" --report "$T/catedra-report.json" \
    > "$RUNNER_TEMP/ending.json"; then
  echo "::error::the $CHAIR run on $TARGET is not delivered; its log is $RUN_URL"
  exit 1
fi
OUTCOME=$(jq -r .outcome "$RUNNER_TEMP/ending.json")
NOTE=$(jq -r .note "$RUNNER_TEMP/ending.json")
OBSTRUCTION=$(jq -r '.obstruction // empty' "$RUNNER_TEMP/ending.json")
NEXT_ACTION=$(jq -er .next_action "$RUNNER_TEMP/ending.json")
TOKENS=$(jq -r '.tokens // empty' "$RUNNER_TEMP/ending.json")
KEEP=$(jq -r .keep "$RUNNER_TEMP/ending.json")
SLUG=$(printf '%s' "$TARGET" | tr -c 'A-Za-z0-9-' '-')

# Apply only in a temporary index. Even the log writer below reads the trusted
# checkout's Python and catalogue, never files supplied by the chair.
TREE=$(git rev-parse 'HEAD^{tree}')
if [[ "$KEEP" == true ]]; then
  TREE=$(python3 -B -m tools.verify.automation catedra "$T/change.patch" "$GITHUB_SHA")
  if [[ "$CHAIR" == referee ]]; then
    [[ "$TREE" == "$(git rev-parse 'HEAD^{tree}')" ]] || { echo '::error::a referee cannot edit the target'; exit 1; }
    if [[ "$OUTCOME" == verdict && "$TARGET" == MF-OP-* ]]; then
      digest=$(python3 -B -m tools.verify.catedra status "$TARGET" --chair referee | jq -er .target_sha256)
      grep -Fq "$digest" "$T/catedra-comment.md" || { echo '::error::referee comment must identify the reviewed target'; exit 1; }
    fi
  fi
fi
if [[ $(git ls-remote --refs origin refs/heads/main) != "$GITHUB_SHA"$'\t'refs/heads/main ]]; then
  echo '::error::main moved since dispatch; run again on its new head'
  exit 1
fi

PR=""
COMMENT=""
PARENT=$GITHUB_SHA
BRANCH=catedra/log
LEASE=""
if [[ "$TREE" != "$(git rev-parse 'HEAD^{tree}')" ]]; then
  BRANCH="catedra/$CHAIR-${SLUG#-}-${RUN_URL##*/}"
  PARENT=$(git commit-tree "$TREE" -p "$GITHUB_SHA" -m "$CHAIR on $TARGET: $OUTCOME")
  git push -q --force-with-lease="refs/heads/$BRANCH:" origin "$PARENT:refs/heads/$BRANCH"
  LEASE=$PARENT
  { echo "$CHAIR run on $TARGET (model $MODEL, run $RUN_URL)."; echo;
    echo "outcome: $OUTCOME. $NOTE"; } > "$RUNNER_TEMP/pr.md"
  PR=$(gh pr create --head "$BRANCH" --base main --title "$CHAIR on $TARGET: $OUTCOME" --body-file "$RUNNER_TEMP/pr.md")
else
  # Rebuild the log on the dispatch revision. Never overwrite an update made
  # between reading this branch and publishing the accumulated rows.
  remote=$(git ls-remote --refs origin refs/heads/catedra/log)
  if [[ -n "$remote" ]]; then
    git fetch -q --no-tags origin refs/heads/catedra/log
    LEASE=$(git rev-parse FETCH_HEAD)
    [[ "$remote" == "$LEASE"$'\t'refs/heads/catedra/log ]] || { echo '::error::log branch moved'; exit 1; }
    git show "$LEASE:$LOG" > "$RUNNER_TEMP/log.jsonl"
    grep -vxF -f "$LOG" "$RUNNER_TEMP/log.jsonl" >> "$LOG" || [[ $? == 1 ]]
  fi
fi
if [[ "$KEEP" == true && -n "$ISSUE" ]]; then
  if [[ ! -s "$T/catedra-comment.md" ]]; then
    printf '%s chair, model: %s.\n\n%s\n' "${CHAIR^}" "$MODEL" "$NOTE" > "$T/catedra-comment.md"
  fi
  if [[ -n "$PR" ]]; then printf '\nPull request: %s\n' "$PR" >> "$T/catedra-comment.md"; fi
  printf '\nRun: %s\n' "$RUN_URL" >> "$T/catedra-comment.md"
  COMMENT=$(gh issue comment "$ISSUE" --body-file "$T/catedra-comment.md")
fi
python3 -B -m tools.verify.catedra log --chair "$CHAIR" --model "$MODEL" --target "$TARGET" \
  ${ISSUE:+--issue "$ISSUE"} --outcome "$OUTCOME" --note="$NOTE" \
  ${OBSTRUCTION:+--obstruction="$OBSTRUCTION"} --next-action="$NEXT_ACTION" \
  ${TOKENS:+--tokens "$TOKENS"} --link "${PR:-${COMMENT:-$RUN_URL}}"
git read-tree "$TREE"
git add -- "$LOG"
logged=$(git commit-tree "$(git write-tree)" -p "$PARENT" -m "attempt log: $CHAIR on $TARGET, $OUTCOME")
git push -q --force-with-lease="refs/heads/$BRANCH:$LEASE" origin "$logged:refs/heads/$BRANCH"
if [[ -z "$PR" && -z "$(gh pr list --head catedra/log --state open --json number -q '.[0].number')" ]]; then
  gh pr create --head catedra/log --base main --title "attempt log" \
    --body "rows of chair runs that changed nothing in the library. merge when convenient."
fi
