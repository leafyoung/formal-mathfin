// One neighbourhood of the same labelled graph used by the full program tree.
(() => {
  const $ = id => document.getElementById(id);
  const data = JSON.parse($("tree-data").textContent);
  const nodes = new Map(data.nodes.map(n => [n.l, {...n, users: []}]));
  for (const n of nodes.values()) for (const u of n.u) nodes.get(u)?.users.push(n.l);
  const view = $("connections"), search = $("node-search"), select = $("node-status");
  const results = $("node-results");
  const names = {proved:"Checked", frontier:"Unproved", partial:"Partial", upstream:"Upstream"};
  const route = key => "tree.html?node=" + encodeURIComponent(key);
  function el(tag, cls, text) {
    const item = document.createElement(tag);
    item.className = cls;
    if (text) item.textContent = text;
    return item;
  }
  function link(text, url) {
    const a = el("a", "", text);
    a.href = url;
    return a;
  }
  function status(n) {
    return el("span", "badge " + (n.s === "proved" ? "ok" : n.s === "frontier" ? "open" : ""), names[n.s]);
  }
  function choice(n) {
    const a = link(n.t, route(n.l));
    a.className = "node";
    a.dataset.node = n.l;
    a.dataset.state = n.s;
    a.prepend(status(n));
    return a;
  }
  // Only visible links are drawn. Longer neighbourhoods expand in the same order as the text list.
  function connections() {
    const svg = view.querySelector("svg.edges");
    svg.replaceChildren();
    if (matchMedia("(max-width: 800px)").matches) return;
    const box = view.getBoundingClientRect();
    const mid = view.querySelector(".chosen").getBoundingClientRect();
    for (const item of view.querySelectorAll(".node")) {
      const rect = item.getBoundingClientRect();
      if (!rect.width) continue;
      const left = rect.left < mid.left;
      const x1 = (left ? rect.right : mid.right) - box.left;
      const x2 = (left ? mid.left : rect.left) - box.left;
      const y1 = (left ? rect.top + rect.height / 2 : mid.top + mid.height / 2) - box.top;
      const y2 = (left ? mid.top + mid.height / 2 : rect.top + rect.height / 2) - box.top;
      const c = (x1 + x2) / 2;
      const path = document.createElementNS(svg.namespaceURI, "path");
      path.setAttribute("d", "M" + x1 + " " + y1 + " C" + c + " " + y1 + " " + c + " " + y2 + " " + x2 + " " + y2);
      if (view.dataset.state === "frontier" || item.dataset.state === "frontier") path.setAttribute("stroke-dasharray", "5 4");
      svg.append(path);
    }
  }
  function neighbours(title, keys, cls) {
    const list = keys.map(k => nodes.get(k)).filter(Boolean);
    const group = el("div", cls);
    group.append(el("h2", "", title + " (" + list.length + ")"));
    if (!list.length) group.append(el("p", "muted", "None recorded"));
    list.slice(0, 4).forEach(n => group.append(choice(n)));
    if (list.length > 4) {
      const extra = el("details", "");
      extra.append(el("summary", "", "Show " + (list.length - 4) + " more"));
      list.slice(4).forEach(n => extra.append(choice(n)));
      extra.ontoggle = connections;
      group.append(extra);
    }
    return group;
  }
  const initial = nodes.get("thm:first-ftap") || nodes.values().next().value;
  function draw(focus) {
    const key = new URLSearchParams(location.search).get("node");
    const n = nodes.get(key) || initial;
    const card = el("article", "chosen");
    const head = el("h2", "", n.t);
    head.tabIndex = -1;
    const meta = el("div", "node-state", data.cellName[n.p + (n.b ? "/" + n.b : "")]);
    meta.prepend(status(n));
    const statement = el("p", "");
    statement.tabIndex = 0;
    for (const part of (n.x || "").split(/(`[^`]+`)/)) {
      if (part.startsWith("`")) statement.append(el("code", "", part.slice(1,-1)));
      else statement.append(part);
    }
    const actions = el("div", "actions");
    actions.append(link("Blueprint", "blueprint.html#bp-" + n.l));
    if (n.h) actions.append(link("Lean statement", n.h));
    if (n.s === "frontier") for (const [id, state, pr] of n.i) {
      if (state === "o" && !pr) actions.append(link("Issue #" + id, data.repo + "/issues/" + id));
    }
    card.append(meta, head, statement, actions);
    if (window.renderMathInElement) renderMathInElement(statement, {
      delimiters:[{left:"$$",right:"$$",display:true},{left:"$",right:"$",display:false}],throwOnError:false
    });
    const edges = document.createElementNS("http://www.w3.org/2000/svg", "svg");
    edges.classList.add("edges");
    edges.setAttribute("aria-hidden","true");
    view.dataset.state = n.s;
    view.replaceChildren(card, neighbours("Builds on", n.u, "previous"), neighbours("Used by", n.users, "next"), edges);
    if (focus) head.focus();
    connections();
  }
  const fold = text => text.normalize("NFD").replace(/\p{M}/gu, "").toLowerCase();
  function find() {
    results.replaceChildren();
    if (!search.value.trim() && !select.value) return;
    const terms = fold(search.value.trim()).split(/\s+/);
    const hits = [...nodes.values()].filter(n => {
      if (select.value && n.s !== select.value) return false;
      const text = fold([n.t,n.l,n.d,n.ln].join(" "));
      return terms.every(t => text.includes(t));
    });
    const count = el("p","muted",hits.length ? hits.length + " matches" : "No matches. Clear the status or search for a shorter name.");
    count.setAttribute("role", "status");
    results.append(count);
    const list = el("div","matches");
    hits.forEach(n => list.append(choice(n)));
    results.append(list);
  }
  $("node-form").onsubmit = e => { e.preventDefault(); results.querySelector("a")?.click(); };
  $("node-form").onreset = () => results.replaceChildren();
  $("explorer").onclick = e => {
    const a = e.target.closest("[data-node]");
    if (!a || e.metaKey || e.ctrlKey || e.shiftKey || e.altKey) return;
    e.preventDefault();
    history.pushState(null, "", a.href);
    $("node-form").reset();
    draw(true);
  };
  select.onchange = find;
  search.oninput = find;
  addEventListener("popstate", () => draw(false));
  draw(false);
  new ResizeObserver(connections).observe(view);

  // The large zoomable SVG and D3 are opt-in. Keep their controls and links intact.
  const full = $("whole-tree");
  function load(src) {
    return new Promise((resolve,reject) => {
      const script = document.createElement("script");
      script.src = src;
      script.onload = resolve;
      script.onerror = reject;
      document.head.append(script);
    });
  }
  full.ontoggle = async () => {
    if (!full.open) return;
    full.ontoggle = null;
    try {
      await load("assets/vendor/d3.min.js");
      await load("assets/tree.js");
    } catch (_) {
      $("tree-box").textContent = "The full tree could not be loaded. Use the dependency view above or open the blueprint.";
    }
  };
})();
