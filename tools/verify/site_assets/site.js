// Navigation, discovery and reading aids. Documentation is static HTML.
(() => {
  const root = document.documentElement;
  const base = document.body.dataset.base || "";
  const byId = id => document.getElementById(id);
  const element = (tag, cls, text) => {
    const el = document.createElement(tag);
    if (cls) el.className = cls;
    if (text) el.textContent = text;
    return el;
  };
  const theme = byId("theme"), system = matchMedia("(prefers-color-scheme: dark)");
  const dark = () => root.dataset.theme ? root.dataset.theme === "dark" : system.matches;
  const reflect = () => theme.setAttribute("aria-pressed", dark());
  reflect();
  system.addEventListener("change", reflect);
  theme.onclick = () => {
    root.dataset.theme = dark() ? "light" : "dark";
    reflect();
    try { localStorage.setItem("mf-theme", root.dataset.theme); } catch (_) {}
  };

  const toggle = byId("nav-toggle"), nav = byId("navigation");
  const closeMenus = except => nav.querySelectorAll("details[open]").forEach(m => {
    if (m !== except) m.open = false;
  });
  const closeNav = () => { toggle.setAttribute("aria-expanded", false); closeMenus(); };
  toggle.onclick = () => toggle.setAttribute("aria-expanded", toggle.getAttribute("aria-expanded") !== "true");
  document.addEventListener("click", e => {
    if (e.target.closest("#nav-toggle")) return;
    if (!nav.contains(e.target) || e.target.closest("a")) closeNav();
    else closeMenus(e.target.closest("details"));
  });
  document.addEventListener("focusin", e => {
    if (!nav.contains(e.target) && e.target !== toggle) closeNav();
    else closeMenus(e.target.closest("details"));
  });
  document.addEventListener("keydown", e => {
    if (e.key !== "Escape") return;
    const menu = nav.querySelector("details[open]");
    if (menu) { closeMenus(); menu.querySelector("summary").focus(); }
    else if (toggle.getAttribute("aria-expanded") === "true") { closeNav(); toggle.focus(); }
  });

  // Mobile and non-scripted readers use the native disclosure list.
  const featured = document.querySelector(".featured");
  if (featured) {
    const entries = [...featured.children];
    const narrow = matchMedia("(max-width: 800px)");
    let active = 0;
    function layout() {
      featured.classList.toggle("split", !narrow.matches);
      if (narrow.matches) {
        featured.replaceChildren(...entries);
        entries[active].open = true;
        return;
      }
      active = Math.max(0, entries.findIndex(e => e.open));
      const list = element("div", "chooser");
      const info = element("div", "excerpt");
      info.setAttribute("aria-live", "polite");
      const pick = i => {
        active = i;
        [...list.children].forEach((b,j) => b.setAttribute("aria-pressed", i === j));
        info.replaceChildren(entries[i].querySelector("div").cloneNode(true));
      };
      entries.forEach((entry, i) => {
        const b = element("button", "", entry.querySelector("summary").textContent);
        const arrow = entry.querySelector("svg").cloneNode(true);
        arrow.style.transform = "rotate(-90deg)";
        b.append(arrow);
        b.onclick = () => pick(i);
        list.append(b);
      });
      pick(active);
      featured.replaceChildren(list, info);
    }
    narrow.addEventListener("change", layout);
    layout();
  }

  const render = el => {
    if (window.renderMathInElement) renderMathInElement(el, {
      delimiters: [{left: "$$", right: "$$", display: true}, {left: "$", right: "$", display: false}],
      throwOnError: false, ignoredTags: ["script","noscript","style","textarea","pre","code"],
    });
  };
  document.querySelectorAll("[data-math]").forEach(el => {
    const folded = el.closest("details:not([open])");
    if (folded) folded.addEventListener("toggle", () => render(el), {once: true});
    else render(el);
  });

  // Keep shareable anchors usable even inside collapsed sections and filtered lists.
  const fold = s => s.toLowerCase().normalize("NFD").replace(/\p{M}/gu, "").replace(/[-–—]/g, " ");
  const filters = [];
  document.querySelectorAll("input[data-filter]").forEach(box => {
    const scope = document.querySelector(box.dataset.filter);
    const items = [...scope.querySelectorAll("[data-text]")].map(el => [el, fold(el.dataset.text)]);
    const sections = [...scope.querySelectorAll("section, .topic")];
    const select = box.dataset.select && byId(box.dataset.select);
    const params = new URLSearchParams(location.search);
    if (select && params.has("s")) select.value = params.get("s");
    if (params.has("q")) box.value = params.get("q");
    const count = element("span", "filter-count muted");
    count.setAttribute("role", "status");
    box.after(count);
    const apply = () => {
      const terms = fold(box.value.trim()).split(/\s+/).filter(Boolean);
      let n = 0;
      items.forEach(([el, text]) => {
        el.hidden = !terms.every(t => text.includes(t)) ||
          Boolean(select?.value && !el.dataset.tags?.split(" ").includes(select.value));
        n += !el.hidden;
      });
      sections.forEach(s => {
        const matches = s.querySelectorAll("[data-text]:not([hidden])").length;
        s.hidden = !matches;
        if (s.classList.contains("topic")) {
          s.querySelector(".topic-count").textContent = matches;
          s.open = Boolean(matches && (terms.length || (select?.value && n <= 50)));
        }
      });
      count.textContent = n ? n === items.length ? "" : n + " of " + items.length : "No matches. Try fewer words or clear the filter.";
    };
    function update(keepAnchor = false) {
      apply();
      const url = new URL(location.href);
      for (const [key, value] of [["q", box.value.trim()], ["s", select?.value]]) {
        if (value) url.searchParams.set(key, value);
        else url.searchParams.delete(key);
      }
      if (!keepAnchor) url.hash = "";
      history.replaceState(null, "", url);
    }
    box.addEventListener("input", () => update());
    if (select) select.addEventListener("change", () => update());
    filters.push({scope, reset: () => { box.value = ""; if (select) select.value = ""; update(true); }});
    if (box.value || select?.value) apply();
  });
  function reveal() {
    let el;
    try { el = byId(decodeURIComponent(location.hash.slice(1))); } catch (_) { return; }
    if (!el || !location.hash) return;
    if (el.closest("[hidden]")) filters.filter(f => f.scope.contains(el)).forEach(f => f.reset());
    for (let d = el.closest("details"); d; d = d.parentElement.closest("details")) d.open = true;
    el.scrollIntoView();
  }
  addEventListener("hashchange", reveal);
  if (location.hash) document.fonts.ready.then(reveal);

  document.querySelectorAll("[data-lean]").forEach(card => {
    const name = card.dataset.lean;
    const b = element("button", "copy-check", "Copy Lean check");
    b.dataset.copy = "import MathFinLib\n\n#check " + name + "\n#print axioms " + name;
    b.title = b.dataset.copy;
    card.querySelector(".decl-h").append(b);
  });

  let notify;
  document.addEventListener("click", async e => {
    const btn = e.target.closest("[data-copy]");
    if (!btn) return;
    const value = btn.dataset.copy || btn.closest(".snippet").querySelector("pre").textContent;
    try {
      await navigator.clipboard.writeText(value);
      byId("feedback").textContent = "Copied";
    } catch (_) {
      byId("feedback").textContent = "Copy unavailable. Select the text to copy it.";
    }
    clearTimeout(notify);
    notify = setTimeout(() => { byId("feedback").textContent = ""; }, 2500);
  });
  // ---------------------------------------------------------------- the corpus, filtered across areas
  const form = document.getElementById("corpus-filter");
  if (form) {
    const out = document.getElementById("corpus-results");
    const overview = document.getElementById("corpus-areas");
    const { a, s, q } = form.elements;
    const names = Object.fromEntries([...a.options].map((o) => [o.value, o.text]));
    const statuses = Object.fromEntries([...s.options].map((o) => [o.value, o.text]));
    let data = null, shown = 0, hits = [];
    const more = () => {
      out.querySelector("button")?.remove();
      hits.slice(shown, shown + 100).forEach((r) => {
        const div = element("div", "entry");
        const eid = element("div", "eid", `${r.i} · ${names[r.a]} · ${statuses[r.s] || r.s}`);
        r.m.forEach((m) => {
          const link = element("a", "", m.slice(m.lastIndexOf(".") + 1));
          link.href = `${base}m/${m}.html`;
          eid.append(" · ", link);
        });
        const entry = element("a", "", "Scope and Lean proof");
        entry.href = base + "corpus/" + r.a + ".html#" + encodeURIComponent(r.i);
        div.append(eid, element("div", "ename", r.n), element("p", "", r.d), entry);
        out.append(div);
      });
      shown = Math.min(shown + 100, hits.length);
      if (shown < hits.length) {
        const b = element("button", "more", `Show more (${hits.length - shown} left)`);
        b.type = "button"; b.onclick = more;
        out.append(b);
      }
    };
    let version = 0;
    const apply = async () => {
      const id = ++version;
      const text = q.value.toLowerCase().trim();
      const params = new URLSearchParams();
      for (const [k, v] of [["a", a.value], ["s", s.value], ["q", text]]) if (v) params.set(k, v);
      history.replaceState(null, "", params.size ? `?${params}` : location.pathname + location.hash);
      out.textContent = "";
      overview.hidden = params.size > 0;
      if (!params.size) return;
      let rows;
      try {
        data ||= fetch(`${base}corpus.json`).then(r => r.json());
        rows = await data;
      } catch (_) {
        data = null;
        if (id === version) {
          out.textContent = "The entries could not be loaded. Open an area below.";
          overview.hidden = false;
        }
        return;
      }
      if (id !== version) return;
      hits = rows.filter((r) => (!a.value || r.a === a.value) && (!s.value || r.s === s.value)
        && (!text || `${r.i} ${r.n} ${r.d}`.toLowerCase().includes(text)));
      shown = 0;
      out.textContent = "";
      out.append(element("p", "muted", hits.length === 1 ? "1 entry" : `${hits.length} entries`));
      more();
    };
    const start = new URLSearchParams(location.search);
    a.value = start.get("a") || ""; s.value = start.get("s") || ""; q.value = start.get("q") || "";
    form.addEventListener("input", apply);
    form.addEventListener("submit", (e) => e.preventDefault());
    if (start.size) apply();
  }

  const dialog = byId("finder"), box = byId("q"), out = byId("results");
  const status = byId("q-status"), scope = byId("search-kind");
  let worker, serial = 0, selected = -1, timer;
  let searching = false, moved = false, submit = false;
  const choices = [
    ["Theorems and scope","landmarks.html"], ["All modules","modules.html"],
    ["Worked applications","applications.html"], ["Contract builder","build.html"],
    ["Program tree","tree.html"], ["Research frontier","frontier.html"],
  ].map(([n, u]) => ({n, u}));
  const choose = i => {
    out.children[selected]?.setAttribute("aria-selected", false);
    selected = i;
    const a = out.children[i];
    if (a) {
      a.setAttribute("aria-selected", true);
      box.setAttribute("aria-activedescendant", a.id);
      a.scrollIntoView({block: "nearest"});
    } else box.removeAttribute("aria-activedescendant");
  };
  const show = (hits, message) => {
    const old = moved && out.children[selected]?.href;
    out.replaceChildren();
    status.textContent = message;
    hits.forEach((r, i) => {
      const a = element("a");
      a.href = base + r.u;
      a.id = "hit-" + i;
      a.setAttribute("role","option");
      a.tabIndex = -1;
      a.append(element("div", "r-name" + (r.m ? " mono" : ""), r.n));
      const kind = {landmark: "Headline theorem", frontier: "Frontier · unproved",
        input: "Shared input", def: "Definition"}[r.k] || r.k;
      if (kind) a.append(element("div","r-mod",kind + (r.m ? " · " + r.m : "")));
      if (r.d) a.append(element("div","r-doc",r.d));
      out.append(a);
    });
    box.setAttribute("aria-expanded", hits.length > 0);
    choose(hits.length ? Math.max(0, [...out.children].findIndex(a => a.href === old)) : -1);
  };
  const fail = () => {
    searching = submit = false;
    show(choices, "Search unavailable. Browse these pages.");
  };
  function search() {
    const id = ++serial, text = box.value.trim(), kind = scope.value;
    clearTimeout(timer);
    moved = submit = false;
    searching = Boolean(text);
    if (!text) return show(choices, "Quick links");
    show([], "Searching…");
    timer = setTimeout(() => {
      try {
        if (!worker) {
          worker = new Worker(base + "assets/search.js");
          worker.onerror = () => { worker.terminate(); worker = null; fail(); };
          worker.onmessage = ({data}) => {
            if (data.id !== serial) return;
            const {pending, failed, count, hits} = data;
            searching = pending > 0;
            if (failed && !pending && !count) return fail();
            const total = count > hits.length ? "First " + hits.length + " of " + count : count + (count === 1 ? " result" : " results");
            show(hits, pending ? "Searching declarations…" : failed ? "Partial results" :
              count ? total : "No matches. Try fewer words or another category.");
            if (submit && !searching) out.children[selected]?.click();
          };
        }
        worker.postMessage({id, text, kind});
      } catch (_) { fail(); }
    }, 80);
  }
  const open = trigger => {
    closeNav();
    scope.value = trigger?.dataset.search || "";
    dialog.showModal();
    box.focus();
    box.select();
    search();
  };
  document.querySelectorAll("[data-search]").forEach(b => b.onclick = () => open(b));
  dialog.querySelector("[data-close]").onclick = () => dialog.close();
  dialog.addEventListener("click", e => {
    if (e.target === dialog || e.target.closest('a')) dialog.close();
  });
  dialog.addEventListener("close", () => { serial++; clearTimeout(timer); });
  box.addEventListener("input", search);
  scope.onchange = () => { box.focus(); search(); };
  box.addEventListener("keydown", e => {
    if (e.key === "ArrowDown" || e.key === "ArrowUp") {
      e.preventDefault();
      moved = Boolean(out.children.length);
      if (moved) choose((selected + (e.key === "ArrowDown" ? 1 : -1) + out.children.length) % out.children.length);
    } else if (e.key === "Enter") {
      e.preventDefault();
      if (searching && !moved) submit = true;
      else out.children[selected]?.click();
    } else if (e.key === "Escape") { e.preventDefault(); dialog.close(); }
  });
  document.addEventListener("keydown", e => {
    if (dialog.open || e.defaultPrevented || e.altKey) return;
    if (((e.metaKey || e.ctrlKey) && e.key.toLowerCase() === "k") ||
        (e.key === "/" && !e.target.matches("input,textarea,select,[contenteditable]"))) {
      e.preventDefault();
      open();
    }
  });
})();
