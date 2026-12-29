import { pretty } from "./math.js";
const REPO = "https://github.com/seawolf-seno/omaphysics-proofs";
const $ = (id) => document.getElementById(id);
const store = { get(k, d) { try { return JSON.parse(localStorage.getItem(k)) ?? d; } catch { return d; } }, set(k, v) { try { localStorage.setItem(k, JSON.stringify(v)); } catch { /* private window: kept for this visit only */ } } };

// Build elements from text, never from strings of HTML.
function el(tag, props = {}, ...children) {
  const node = document.createElement(tag);
  for (const [k, v] of Object.entries(props)) if (k.startsWith("on")) node.addEventListener(k.slice(2), v); else if (k in node && k !== "list") node[k] = v; else node.setAttribute(k, v);
  node.append(...children.flat().filter((c) => c != null && c !== false));
  return node;
}
// Question text is HTML from another repo: keep a short list of plain tags and drop every attribute.
const KEEP = new Set(["P", "I", "B", "SUB", "SUP", "BR", "UL", "OL", "LI", "TABLE", "TR", "TH", "TD", "CODE", "H3"]);
function safeHtml(html) {
  const out = document.createDocumentFragment();
  const copy = (from, to) => { for (const n of from.childNodes) {
    if (n.nodeType === 3) to.append(n.data);
    else if (n.nodeType === 1 && !["SCRIPT", "STYLE"].includes(n.tagName)) { const t = KEEP.has(n.tagName) ? document.createElement(n.tagName) : document.createElement("span"); copy(n, t); to.append(t); }
  } };
  copy(new DOMParser().parseFromString(html, "text/html").body, out);
  return out;
}

const data = await (await fetch("data.json")).json();
const units = new Map();
function unitQuestions(source, n) {
  const key = `${source.commit}/${n}`;
  if (!units.has(key)) units.set(key, fetch(`https://raw.githubusercontent.com/${source.repo}/${source.commit}/data/unit-${n}.json`).then((r) => { if (!r.ok) throw new Error(r.status); return r.json(); }));
  return units.get(key);
}

let reviews = store.get("reviews", {});      // name -> {q, m, verdict, note}
let set = null, setAnswers = {}, at = 0;
const nameOf = (i) => i.id.replace(/^physics-1\.q\./, "").replace(/[^a-z0-9]+/gi, "_");
const mine = (i) => { const r = reviews[nameOf(i)]; return r && r.q === i.q && r.m === i.m ? r : null; };
function list() {
  if (set) return set.items;
  const unit = Number($("unit").value), all = $("show").value === "all";
  return data.items.filter((i) => (!unit || i.unit === unit) && (all || ((i.state === "proved" || i.state === "open") && !mine(i))));
}

function modelView(model, pick) {
  const line = (c, k) => {
    const body = el("span", {}, el("span", { className: "eq" }, pretty(c.text)), el("span", { className: "muted" }, c.doc || (c.role === "given" ? "given in the question" : "")));
    return el("li", {}, pick ? el("label", {}, pick(k), body) : body);
  };
  const indexed = model.conditions.map((c, k) => [c, k]);
  const given = indexed.filter(([c]) => c.role === "given"), laws = indexed.filter(([c]) => c.role !== "given");
  return [
    el("h2", {}, "The model in words"), el("p", {}, model.plain),
    el("h2", {}, "Symbols"), el("ul", { className: "lines" }, model.unknowns.map((u) => el("li", {}, el("span", { className: "eq" }, pretty(u.name)), ": " + u.doc))),
    given.length ? [el("h2", {}, "Given values"), el("ul", { className: "lines" }, given.map(([c, k]) => line(c, k)))] : null,
    el("h2", {}, "Laws and conditions"), el("ul", { className: "lines" }, laws.map(([c, k]) => line(c, k))),
    model.answer ? el("p", {}, "The answer is ", el("span", { className: "eq" }, pretty(model.answer)), ".") : null,
    model.claims ? [el("h2", {}, "What each choice claims"), el("ul", { className: "lines" }, model.claims.map((c) => el("li", {}, `${c.id}: `, el("span", { className: "eq" }, pretty(c.text)))))] : null,
    model.helpers?.length ? [el("h2", {}, "Words used above"), el("ul", { className: "lines" }, model.helpers.map((h) => el("li", {}, el("b", {}, h.name + ": "), h.doc, el("span", { className: "muted eq" }, pretty(h.text)))))] : null,
  ].flat();
}
const plainHtml = (html) => { const d = el("span"); d.append(safeHtml(html)); return d; };
function keyView(q) {
  if (q.type === "numeric") return `${q.answer} ${q.unit || ""}`.trim();
  if (q.type === "expression") return q.answer;
  return (q.correctIds || [q.correct]).join(", ");
}

async function render() {
  const items = list();
  at = Math.max(0, Math.min(at, items.length - 1));
  const card = $("card");
  renderSend();
  if (!items.length) { card.hidden = true; $("message").textContent = "Nothing left to review here. Thank you!"; return; }
  const item = items[at];
  $("message").textContent = `Question ${at + 1} of ${items.length}`;
  let q;
  try { q = (await unitQuestions(set ? set.source : data.source, item.unit)).questions[item.id]; } catch { $("message").textContent = "The question text couldn’t be loaded. Check your connection and reload."; card.hidden = true; return; }
  if (list()[at] !== item) return; // moved on while loading
  const question = el("div", { className: "question" }); question.append(safeHtml(q.prompt));
  const choices = q.choices ? el("ul", { className: "lines" }, q.choices.map((c) => el("li", {}, `${c.id}: `, plainHtml(c.html)))) : null;
  card.replaceChildren(...[question, choices, set ? classForm(item) : teacherForm(item, q)].flat().filter(Boolean),
    el("div", { className: "actions" }, el("button", { type: "button", onclick: () => { at--; render(); } , disabled: at === 0 }, "Previous"), el("button", { type: "button", onclick: () => { at++; render(); }, disabled: at >= items.length - 1 }, "Next")));
  card.hidden = false;
}

function teacherForm(item, q) {
  const old = mine(item), name = nameOf(item);
  const note = el("textarea", { rows: 2, value: old?.note || "", maxLength: 300, "aria-label": "Note" });
  const save = (verdict) => { reviews[name] = { q: item.q, m: item.m, verdict, note: note.value.trim() }; store.set("reviews", reviews); if ($("show").value === "all") at++; render(); };
  const button = (verdict, label) => el("button", { type: "button", onclick: () => save(verdict), "aria-pressed": String(old?.verdict === verdict) }, label);
  return [
    el("p", {}, "Answer key: ", el("span", { className: "key" }, keyView(q))),
    ...(item.model ? modelView(item.model) : [el("p", {}, `Lean can’t settle this one. ${item.why || ""} Is the answer key right?`)]),
    item.unused.length ? el("p", { className: "warn" }, `In the question but not in the model: ${item.unused.join(", ")}. Is that right?`) : null,
    el("p", { className: "muted" }, `${item.teachers} of ${data.needed} teachers have agreed so far.`),
    el("h2", {}, item.model ? "Are these the right equations and values for this question?" : "Is the key right?"),
    note, el("p", { className: "muted" }, "A note is optional if you agree. If something’s wrong, say what."),
    el("div", { className: "actions" }, button("agree", "Yes, it matches"), button("disagree", "Something’s wrong"), button("unsure", "I can’t tell")),
  ];
}

function classForm(item) {
  const key = item.id, answer = setAnswers[key] || {};
  const put = (patch) => { setAnswers[key] = { ...setAnswers[key], ...patch }; store.set(`set:${set.set}`, setAnswers); };
  const pick = answer.verdict === "wrong" ? (k) => el("input", { type: "radio", name: "line", checked: answer.line === k, onchange: () => put({ line: k }) }) : null;
  const button = (verdict, label) => el("button", { type: "button", "aria-pressed": String(answer.verdict === verdict), onclick: () => { put({ verdict, line: verdict === "right" ? undefined : answer.line }); render(); } }, label);
  return [
    ...modelView(item.model, pick),
    el("h2", {}, "Does this model match the question?"),
    el("div", { className: "actions" }, button("right", "Yes, every line is right"), button("wrong", "No, one line is wrong")),
    answer.verdict === "wrong" ? el("p", {}, "Choose the wrong line above.") : null,
    answer.verdict ? el("label", {}, "How do you know? Use the physics, in your own words.", el("textarea", { rows: 3, maxLength: 1000, value: answer.why || "", oninput: (e) => put({ why: e.target.value }) })) : null,
  ];
}

function download(name, text) {
  const url = URL.createObjectURL(new Blob([text], { type: "application/json" }));
  el("a", { href: url, download: name }).click(); setTimeout(() => URL.revokeObjectURL(url), 1000);
}
function renderSend() {
  const box = $("send");
  if (set) {
    const done = set.items.filter((i) => setAnswers[i.id]?.verdict && setAnswers[i.id]?.why?.trim()).length;
    const who = el("input", { type: "text", maxLength: 60, value: store.get("student", ""), oninput: (e) => store.set("student", e.target.value), "aria-label": "Your school account name" });
    box.hidden = false;
    box.replaceChildren(el("h2", {}, "Hand in"), el("p", {}, `${done} of ${set.items.length} answered and explained. This saves a file for your teacher; nothing is sent anywhere.`), el("p", {}, "Your school account name"), who,
      el("div", { className: "actions" }, el("button", { type: "button", className: "main", onclick: () => {
        const student = who.value.trim();
        if (!/^[\w.@-]+$/.test(student)) { $("message").textContent = "Enter your school account name first (letters, numbers, and . _ @ - only)."; return; }
        download(`model-review-${student}-${set.set}.json`, JSON.stringify({ schema: "pacos.model-review/1", set: set.set, student, at: new Date().toISOString(), answers: setAnswers }, null, 1));
      } }, "Save for my teacher")));
    return;
  }
  const ready = data.items.filter(mine).slice(0, 25); // a link can only hold so much
  box.hidden = !ready.length;
  if (!ready.length) return;
  const adult = el("input", { type: "checkbox", id: "adult" });
  const body = () => ["I teach, or have taught, physics.", "", "```json", JSON.stringify({ schema: "omaphysics.signoff/1", reviews: ready.map((i) => { const r = mine(i); return [nameOf(i), i.q, i.m, r.verdict, r.note]; }) }), "```"].join("\n");
  box.replaceChildren(el("h2", {}, `Send ${ready.length} review${ready.length > 1 ? "s" : ""}`),
    el("p", {}, "This opens a GitHub issue with your answers filled in. Your GitHub name becomes the public record of who checked them."),
    el("p", {}, el("label", {}, adult, " I teach, or have taught, physics.")),
    el("p", { className: "muted" }, "Students: please use a class set from your teacher instead, so your name stays off the public record."),
    el("div", { className: "actions" }, el("button", { type: "button", className: "main", onclick: () => {
      if (!adult.checked) { $("message").textContent = "Tick the box if you teach, or have taught, physics."; adult.focus(); return; }
      const url = `${REPO}/issues/new?labels=signoff&title=${encodeURIComponent(`Sign-off: ${ready.length} questions`)}&body=`;
      let text = encodeURIComponent(body());
      while (url.length + text.length > 7500 && ready.length > 1) { ready.pop(); text = encodeURIComponent(body()); }
      window.open(url + text, "_blank", "noopener");
    } }, "Send on GitHub"), el("button", { type: "button", onclick: () => { for (const i of ready) delete reviews[nameOf(i)]; store.set("reviews", reviews); render(); } }, "I’ve sent these, clear them")));
}

for (let n = 1; n <= 8; n++) $("unit").append(el("option", { value: n }, String(n)));
$("counts").textContent = `Of ${data.total.toLocaleString("en-US")} questions: ${data.count.proved + data.count.confirmed} proved in Lean, ${data.count.confirmed} of those confirmed by teachers, ${data.count.reviewed} reviewed by teachers without a proof, ${data.count.open} not checked yet.`;
for (const id of ["unit", "show"]) $(id).addEventListener("change", () => { at = 0; render(); });
$("open-set").addEventListener("click", () => $("set-file").click());
$("set-file").addEventListener("change", async (e) => {
  try {
    const opened = JSON.parse(await e.target.files[0].text());
    if (opened.schema !== "omaphysics.class-set/1" || !Array.isArray(opened.items)) throw new Error();
    set = opened; setAnswers = store.get(`set:${set.set}`, {}); at = 0;
    $("title").textContent = "Find the model that’s wrong";
    $("lede").textContent = "Each model below is a set of equations for a physics question. Some have one wrong line. Decide which, and explain how you know.";
    $("counts").textContent = ""; for (const id of ["unit", "show"]) $(id).parentElement.hidden = true;
    render();
  } catch { $("message").textContent = "That file isn’t a class set. Ask your teacher for the .json file."; }
});
render();
