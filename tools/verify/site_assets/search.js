// A dedicated worker keeps the large index off the rendering thread. Only a typed
// declaration query needs search.json. The much smaller directory can answer first.
const files = new Map();
const fold = s => s.toLowerCase().normalize("NFD").replace(/\p{M}/gu, "").replace(/[-–—]/g, " ");
async function load(file) {
  if (!files.has(file)) {
    files.set(file, fetch("../" + file).then(r => {
      if (!r.ok) throw Error(r.status);
      return r.json();
    }).then(rows => rows.map(r => {
      const n = fold(r.n);
      const short = n.slice(n.lastIndexOf(".") + 1);
      return {r, n, short, extra: fold(r.h || r.d || "")};
    })).catch(err => { files.delete(file); throw err; }));
  }
  return files.get(file);
}

function rank(entries, kind, query) {
  const words = query.split(/\s+/);
  const got = [];
  for (const {r, n, short, extra} of entries) {
    const k = r.k === "landmark" ? "theorem" : r.k === "input" ? "application"
      : ["structure","inductive","def"].includes(r.k) ? "definition" : r.k;
    if (kind && kind !== k) continue;
    let score = 0;
    for (const t of words) {
      if (short === t) score += 90;
      else if (short.startsWith(t)) score += 48;
      else if (n.includes(t)) score += 25;
      else if (extra.includes(t)) score += 4;
      else { score = -1; break; }
    }
    if (score < 0) continue;
    if (query === n || query === short) score += 240;
    else if (n.includes(query)) score += 20;
    if (r.k === "landmark") score += 35;
    if (r.k === "module" && query === extra) score += 280;
    if (r.k === "application" && extra.startsWith(query + " ·")) score += 190;
    got.push({score: score - n.length / 200, r});
  }
  return got;
}
let last;
onmessage = async ({data: {id, text, kind}}) => {
  last = id;
  const both = !kind || kind === "theorem";
  const names = both || kind === "definition";
  const query = fold(text);
  const ranked = [];
  let failed = false;
  const sources = kind === "definition" ? [] : ["directory.json"];
  if (names) sources.push("search.json");
  let pending = sources.length;
  for (const file of sources) {
    load(file).then(entries => {
      if (id === last) ranked.push(...rank(entries, kind, query));
    }).catch(() => { failed = true; }).finally(() => {
      if (id !== last) return;
      pending--;
      ranked.sort((a,b) => b.score - a.score || a.r.u.localeCompare(b.r.u, "en"));
      postMessage({id, pending, failed, count: ranked.length, hits: ranked.slice(0, 50).map(a => a.r)});
    });
  }
};
