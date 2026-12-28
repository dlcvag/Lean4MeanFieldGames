"""A review window for `mfg.py review`: what awaits a person, in the browser.

`mfg.py review` still starts in a terminal, since approval is reserved for a person, and then opens
this page on 127.0.0.1. The server accepts requests only with a random token it gives the browser
when it opens it, and only for its own host name, so another page or process can't approve
anything. Each approval records the fingerprint shown on the page, and is refused if the statement
has changed since. The person can add a comment to an approval, and can send any item back for a
re-audit with a comment, which withdraws its audit and their approval of this version, and which the
next auditor is given. They can also ask Codex for a second opinion on an audited item: the asks
are gathered, and one Codex run starts when they finish, writing a comparison of its own that the
window shows next time. Finishing stops the server, then updates notes, ledger and book, and commits.
"""

from __future__ import annotations

import json
import secrets
import threading
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Callable

SECTIONS = ("Statement", "Why it matters", "Fidelity", "References", "Proof idea")
MAX_COMMENT = 4000


def comments(reviews: list[dict], current: str) -> list[dict]:
    """A person's comments on a note, from approvals and re-audit requests, oldest first."""
    return [{"kind": r["kind"], "comment": r["comment"], "date": r.get("date", ""),
             "current": r["fingerprint"] == current}
            for r in reviews if r["kind"] in ("human", "reaudit") and r.get("comment")]


def verdict_line(text: str) -> str:
    """The comparison's verdict line, without its Markdown emphasis, or an empty string."""
    for line in text.splitlines():
        if "Verdict" in line:
            return line.replace("*", "").strip()
    return ""


def source_text(root: Path, decl: dict) -> str:
    """A definition's source as written, from the lines the export recorded, or an empty string.
    Its type alone doesn't say what it means: the body does. A theorem's statement is its type."""
    where = decl.get("range")
    if decl.get("kind") == "theorem" or not where or not decl.get("module"):
        return ""
    relative = Path(*decl["module"].split(".")).with_suffix(".lean")
    for path in (root / "lean" / relative, root / relative):
        if path.is_file():
            lines = path.read_text(encoding="utf-8").splitlines()
            return "\n".join(lines[where["line"] - 1:where["end_line"]]).rstrip()
    return ""


def recorded_comparison(root: Path, reviews: list[dict]) -> Path | None:
    """The first-audit comparison named by the newest audit or objection record whose file is on
    disk, found by the records and not by a file name. A second opinion's file is not it, and the
    old unsuffixed name counts only when a record names it."""
    for record in reversed(reviews):
        name = record.get("comparison")
        if record.get("kind") in ("agent", "objection") and isinstance(name, str) \
                and ".second-opinion." not in name and (root / name).is_file():
            return root / name
    return None


def item_data(root: Path, note_id: str, records: dict, notes: dict, decls: dict,
              verdict: Callable[[Path, str], str], reviews: list[dict] | None = None) -> dict:
    """What the page shows for one note."""
    record, note = records[note_id], notes[note_id]
    decl = decls.get(record["lean_declaration"]) or {}
    comparison = recorded_comparison(root, reviews or [])
    second = root / "reviews" / f"{note_id}.second-opinion.comparison.md"
    second_text = second.read_text(encoding="utf-8") if second.exists() else ""
    links = []
    for link in sorted(set(note.links)):
        if link in records:
            links.append({"id": link, "title": records[link]["title"],
                          "type": records[link]["type"], "review": records[link]["review"]})
    return {
        "id": note_id, "title": record["title"], "type": record["type"],
        "part": record["part"], "chapter": record["chapter"], "origin": record["origin"],
        "label": record["label"], "detail": record["label_detail"], "review": record["review"],
        "fingerprint": record["fingerprint"], "declaration": record["lean_declaration"],
        "signature": decl.get("signature", ""),
        "source": source_text(root, decl),
        "sections": {name: note.sections.get(name, "").strip() for name in SECTIONS},
        "sources": note.front.get("sources", []),
        "path": record["note"],
        "verdict": verdict(root, note_id),
        "audit_current": "agent" in record["valid_reviews"],
        "comparison": comparison.read_text(encoding="utf-8") if comparison else "",
        "links": links,
        "comments": comments(reviews or [], record["fingerprint"]),
        "second": second_text,
        "second_verdict": verdict_line(second_text),
        "second_allowed": False,
    }


def serve(root: Path, ready: list[str], waiting: list[str], data: dict[str, dict],
          approve: Callable[[str, str, str], str], open_browser: bool = True,
          earlier: list[str] | None = None,
          reaudit: Callable[[str, str, str], str] | None = None) -> dict:
    """Serve the page until the person finishes. `earlier` lists what the person approved before,
    which can be sent back for a re-audit too. Returns how many were approved and sent back, and
    the notes for which a second opinion was asked."""
    token = secrets.token_urlsafe(24)
    earlier = earlier or []
    approved: list[str] = []
    sent_back: list[str] = []
    second: list[str] = []
    done = threading.Event()

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *args):  # Quiet: the terminal shows only what matters.
            pass

        def allowed(self) -> bool:
            host = self.headers.get("Host", "")
            ok_host = host == f"127.0.0.1:{self.server.server_address[1]}"
            given = self.headers.get("X-Review-Token") or self.path.partition("t=")[2]
            return ok_host and secrets.compare_digest(given, token)

        def send(self, code: int, body: str, kind: str = "application/json") -> None:
            raw = body.encode("utf-8")
            self.send_response(code)
            self.send_header("Content-Type", f"{kind}; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(raw)

        def do_GET(self):
            if not self.allowed():
                return self.send(403, "Forbidden", "text/plain")
            if self.path.startswith("/data"):
                return self.send(200, json.dumps({
                    "ready": ready, "waiting": waiting, "earlier": earlier, "items": data,
                    "approved": approved, "sent_back": sent_back, "second_asked": second}))
            if self.path.startswith("/?"):
                return self.send(200, PAGE, "text/html")
            return self.send(404, "Not found", "text/plain")

        def do_POST(self):
            if not self.allowed() or self.headers.get("Content-Type") != "application/json":
                return self.send(403, "Forbidden", "text/plain")
            length = int(self.headers.get("Content-Length", "0"))
            body = json.loads(self.rfile.read(length) or b"{}")
            note_id, fingerprint = str(body.get("id", "")), str(body.get("fingerprint", ""))
            comment = str(body.get("comment", "")).strip()
            if len(comment) > MAX_COMMENT:
                return self.send(400, json.dumps({"error": "the comment is too long"}))
            if self.path == "/approve":
                if note_id not in ready or note_id in approved or note_id in sent_back:
                    return self.send(400, json.dumps({"error": "not awaiting your approval"}))
                problem = approve(note_id, fingerprint, comment)
                if problem:
                    return self.send(409, json.dumps({"error": problem}))
                approved.append(note_id)
                return self.send(200, json.dumps({"approved": approved, "sent_back": sent_back}))
            if self.path == "/reaudit":
                if reaudit is None or note_id in sent_back or note_id not in (
                        ready + waiting + earlier):
                    return self.send(400, json.dumps({"error": "can't be sent back from here"}))
                if not comment:
                    return self.send(400, json.dumps({"error": "say what the auditor should check"}))
                problem = reaudit(note_id, fingerprint, comment)
                if problem:
                    return self.send(409, json.dumps({"error": problem}))
                if note_id in approved:
                    approved.remove(note_id)
                sent_back.append(note_id)
                return self.send(200, json.dumps({"approved": approved, "sent_back": sent_back}))
            if self.path == "/second":
                if note_id in second or not data.get(note_id, {}).get("second_allowed"):
                    return self.send(400, json.dumps({"error": "Codex can't give a second opinion here"}))
                second.append(note_id)
                return self.send(200, json.dumps({"second_asked": second}))
            if self.path == "/finish":
                self.send(200, json.dumps({"approved": len(approved), "sent_back": len(sent_back),
                                           "second": len(second)}))
                done.set()
                return None
            return self.send(404, json.dumps({"error": "not found"}))

    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    url = f"http://127.0.0.1:{server.server_address[1]}/?t={token}"
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    print(f"The review is open in your browser. If it didn't open, visit:\n  {url}")
    print("Press Finish there, or Ctrl-C here, when you're done.")
    if open_browser:
        webbrowser.open(url)
    try:
        done.wait()
    except KeyboardInterrupt:
        print()
    server.shutdown()
    return {"approved": len(approved), "sent_back": len(sent_back), "second": second}


PAGE = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Lean4MFG review</title>
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css">
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js"></script>
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js"></script>
<style>
:root {
  --bg: #f7f6f2; --panel: #ffffff; --ink: #1d1d1b; --muted: #6b6a64; --line: #e3e1da;
  --accent: #2f5d8a; --accent-ink: #ffffff; --ok: #2e7d4f; --warn: #a86a12; --code: #f1efe8;
  --select: #e8eef5;
}
@media (prefers-color-scheme: dark) {
  :root {
    --bg: #17181a; --panel: #1f2023; --ink: #e9e7e1; --muted: #9a988f; --line: #33343a;
    --accent: #7fb0e0; --accent-ink: #10161c; --ok: #6cc28f; --warn: #e0a84f; --code: #26272b;
    --select: #273340;
  }
}
* { box-sizing: border-box; }
body { margin: 0; background: var(--bg); color: var(--ink);
  font: 15px/1.55 -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif; }
.app { display: grid; grid-template-columns: 320px 1fr; height: 100vh; }
aside { border-right: 1px solid var(--line); overflow-y: auto; background: var(--panel); }
aside header { position: sticky; top: 0; background: var(--panel); padding: 16px 16px 10px;
  border-bottom: 1px solid var(--line); z-index: 1; }
aside h1 { font-size: 16px; margin: 0 0 4px; }
.progress { color: var(--muted); font-size: 13px; }
.bar { height: 4px; background: var(--line); border-radius: 2px; margin-top: 8px; }
.bar > div { height: 100%; background: var(--ok); border-radius: 2px; width: 0; transition: width .3s; }
.tabs { display: flex; gap: 6px; margin-top: 10px; }
.tabs button { flex: 1; border: 1px solid var(--line); background: transparent; color: var(--ink);
  border-radius: 6px; padding: 4px 6px; font-size: 13px; cursor: pointer; }
.tabs button.on { background: var(--accent); color: var(--accent-ink); border-color: var(--accent); }
.search { width: 100%; margin-top: 10px; border: 1px solid var(--line); border-radius: 6px;
  padding: 6px 8px; background: var(--bg); color: var(--ink); font: inherit; font-size: 13px; }
.where { font-size: 11px; color: var(--muted); margin-left: 4px; }
.group { padding: 10px 16px 4px; font-size: 12px; text-transform: uppercase; letter-spacing: .04em;
  color: var(--muted); }
.entry { display: flex; gap: 8px; align-items: baseline; padding: 6px 16px; cursor: pointer;
  font-size: 14px; }
.entry:hover { background: var(--select); }
.entry.current { background: var(--select); box-shadow: inset 3px 0 var(--accent); }
.dot { width: 8px; height: 8px; border-radius: 50%; flex: none; background: var(--line);
  transform: translateY(-1px); }
.dot.ready { background: var(--accent); }
.dot.done { background: var(--ok); }
.kind { font-size: 11px; color: var(--muted); }
main { overflow-y: auto; }
.page { max-width: 860px; margin: 0 auto; padding: 28px 32px 120px; }
.crumbs { color: var(--muted); font-size: 13px; }
h2 { font-size: 26px; margin: 4px 0 6px; line-height: 1.25; }
.badges { display: flex; gap: 6px; flex-wrap: wrap; margin-bottom: 18px; }
.badge { font-size: 12px; padding: 2px 8px; border-radius: 999px; border: 1px solid var(--line);
  color: var(--muted); }
.badge.ready { color: var(--accent); border-color: var(--accent); }
.badge.done { color: var(--ok); border-color: var(--ok); }
.badge.waiting { color: var(--warn); border-color: var(--warn); }
.card { background: var(--panel); border: 1px solid var(--line); border-radius: 10px;
  padding: 18px 22px; margin-bottom: 16px; }
.card h3 { margin: 0 0 8px; font-size: 13px; text-transform: uppercase; letter-spacing: .05em;
  color: var(--muted); }
.statement { font-size: 17px; }
.statement p:first-child, .card p:first-child { margin-top: 0; }
.card p:last-child { margin-bottom: 0; }
pre { background: var(--code); border-radius: 8px; padding: 12px 14px; overflow-x: auto;
  font: 13px/1.5 "SF Mono", Menlo, Consolas, monospace; margin: 0; white-space: pre-wrap; }
code { background: var(--code); border-radius: 4px; padding: 1px 4px;
  font: 13px "SF Mono", Menlo, Consolas, monospace; }
.verdict { font-weight: 600; }
details summary { cursor: pointer; color: var(--accent); margin-top: 8px; }
.links a { color: var(--accent); cursor: pointer; text-decoration: none; }
.links li { margin: 2px 0; }
.meta { color: var(--muted); font-size: 12px; word-break: break-all; }
.actions { position: fixed; bottom: 0; left: 320px; right: 0; background: var(--panel);
  border-top: 1px solid var(--line); padding: 12px 32px; display: flex; gap: 10px;
  align-items: center; justify-content: center; }
.actions button { border-radius: 8px; padding: 9px 16px; font-size: 14px; cursor: pointer;
  border: 1px solid var(--line); background: transparent; color: var(--ink); }
.actions button.primary { background: var(--ok); color: #fff; border-color: var(--ok); font-weight: 600; }
.actions button:disabled { opacity: .4; cursor: default; }
.actions .finish { margin-left: auto; }
.actions .hint { color: var(--muted); font-size: 12px; }
.actions .why { color: var(--warn); font-size: 13px; }
.actions button.back { border-color: var(--warn); color: var(--warn); }
textarea { width: 100%; min-height: 80px; resize: vertical; border: 1px solid var(--line);
  border-radius: 8px; padding: 10px 12px; background: var(--bg); color: var(--ink);
  font: 14px/1.5 -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif; }
.said { border-left: 3px solid var(--line); padding: 2px 0 2px 12px; margin: 0 0 10px; }
.said .meta { margin-bottom: 2px; }
.badge.back { color: var(--warn); border-color: var(--warn); }
.second { margin-top: 14px; padding-top: 12px; border-top: 1px solid var(--line); }
button.second-ask { margin-top: 12px; font: inherit; font-size: 13px; padding: 6px 12px;
  border-radius: 8px; border: 1px solid var(--accent); color: var(--accent); background: none;
  cursor: pointer; }
kbd { border: 1px solid var(--line); border-bottom-width: 2px; border-radius: 4px; padding: 0 4px;
  font-size: 11px; }
.toast { position: fixed; top: 16px; right: 16px; background: var(--ink); color: var(--bg);
  padding: 10px 14px; border-radius: 8px; opacity: 0; transition: opacity .2s; }
.toast.show { opacity: .92; }
.empty { color: var(--muted); padding: 60px 0; text-align: center; }
@media (max-width: 800px) {
  .app { grid-template-columns: 1fr; grid-template-rows: 40vh 1fr; }
  .actions { left: 0; padding: 10px 16px; flex-wrap: wrap; }
  .page { padding: 20px 16px 140px; }
}
</style>
</head>
<body>
<div class="app">
  <aside>
    <header>
      <h1>Awaiting your review</h1>
      <div class="progress" id="progress"></div>
      <div class="bar"><div id="bar"></div></div>
      <div class="tabs">
        <button id="tab-ready" class="on">Ready</button>
        <button id="tab-waiting">Waiting for audit</button>
        <button id="tab-earlier">Approved</button>
      </div>
      <input id="search" class="search" type="search" autocomplete="off"
        placeholder="Search all notes (press /)" aria-label="Search notes">
    </header>
    <nav id="list"></nav>
  </aside>
  <main><div class="page" id="page"></div></main>
</div>
<div class="actions">
  <button id="prev">← Previous</button>
  <button id="skip">Skip →</button>
  <button id="approve" class="primary">Approve exactly this</button>
  <button id="reaudit" class="back">Send back for re-audit</button>
  <span class="why" id="why"></span>
  <span class="hint"><kbd>A</kbd> approve · <kbd>←</kbd><kbd>→</kbd> move · <kbd>C</kbd> comment</span>
  <button id="finish" class="finish">Finish</button>
</div>
<div class="toast" id="toast"></div>
<script>
const token = new URLSearchParams(location.search).get("t");
let state = null, tab = "ready", current = null, query = "";

const esc = s => s.replace(/[&<>"]/g, c => ({"&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;"}[c]));

function markdown(text) {
  // Notes use paragraphs, lists, $math$, `code`, **bold** and [[links]].
  const titles = state ? state.items : {};
  const inline = s => esc(s)
    .replace(/`([^`]+)`/g, "<code>$1</code>")
    .replace(/\*\*([^*]+)\*\*/g, "<strong>$1</strong>")
    .replace(/\[\[([^\]|]+)(?:\|([^\]]+))?\]\]/g, (m, id, label) => {
      const shown = label || (titles[id] ? titles[id].title : id);
      return titles[id] ? `<a class="jump" data-id="${esc(id)}">${esc(shown)}</a>` : esc(shown);
    });
  return text.split(/\n\s*\n/).map(block => {
    const lines = block.split("\n");
    if (lines.every(l => /^\s*([-*]|\d+\.)\s/.test(l) || !l.trim())) {
      return "<ul>" + lines.filter(l => l.trim())
        .map(l => "<li>" + inline(l.replace(/^\s*([-*]|\d+\.)\s/, "")) + "</li>").join("") + "</ul>";
    }
    return "<p>" + inline(block) + "</p>";
  }).join("");
}

function typeset(el) {
  if (window.renderMathInElement) {
    renderMathInElement(el, {delimiters: [
      {left: "$$", right: "$$", display: true}, {left: "$", right: "$", display: false}],
      throwOnError: false});
  }
}

function toast(text) {
  const t = document.getElementById("toast");
  t.textContent = text; t.classList.add("show");
  setTimeout(() => t.classList.remove("show"), 2200);
}

async function call(path, body) {
  const r = await fetch(path, {method: body ? "POST" : "GET",
    headers: {"X-Review-Token": token, "Content-Type": "application/json"},
    body: body ? JSON.stringify(body) : undefined});
  const data = await r.json();
  if (!r.ok) throw new Error(data.error || r.statusText);
  return data;
}

function haystack(id) {
  const it = state.items[id];
  return [id, it.title, it.label || "", it.declaration || "", it.part, it.chapter,
    (it.sections && it.sections.Statement) || ""].join("\n").toLowerCase();
}

function searched() {
  // Every word must appear somewhere in the note's name, title, label, Lean name or Statement.
  const words = query.toLowerCase().split(/\s+/).filter(Boolean);
  const all = [...new Set([...state.ready, ...state.waiting, ...state.earlier])];
  return all.filter(id => words.every(w => haystack(id).includes(w)));
}

function ids() {
  if (query.trim()) return searched();
  return {ready: state.ready, waiting: state.waiting, earlier: state.earlier}[tab];
}

function where(id) {
  return state.ready.includes(id) ? "ready" : state.waiting.includes(id) ? "waiting for audit"
    : "approved";
}

function renderList() {
  const nav = document.getElementById("list");
  const list = ids();
  let html = "", group = "";
  if (!list.length) html = `<div class="group">${query.trim() ? "No note matches" : "Nothing here"}</div>`;
  else if (query.trim()) html = `<div class="group">${list.length} found</div>`;
  for (const id of list) {
    const it = state.items[id];
    const g = `${it.part} · ${it.chapter}`;
    if (g !== group) { html += `<div class="group">${esc(g)}</div>`; group = g; }
    const done = state.approved.includes(id) || (tab === "earlier" && !state.sent_back.includes(id));
    const dot = state.sent_back.includes(id) ? "" : done ? "done" : (tab === "ready" ? "ready" : "");
    html += `<div class="entry ${id === current ? "current" : ""}" data-id="${esc(id)}">
      <span class="dot ${dot}"></span><span>${esc(it.title)}
      <span class="kind">${it.type === "definition" ? "definition" : ""}</span>${query.trim()
        ? `<span class="where">${where(id)}</span>` : ""}</span></div>`;
  }
  nav.innerHTML = html;
  nav.querySelectorAll(".entry").forEach(e => e.onclick = () => show(e.dataset.id));
  typeset(nav);
  const n = state.ready.length, a = state.approved.length;
  document.getElementById("progress").textContent =
    `${a} of ${n} approved · ${state.waiting.length} waiting for an audit` +
    (state.sent_back.length ? ` · ${state.sent_back.length} sent back` : "");
  document.getElementById("bar").style.width = n ? `${100 * a / n}%` : "0";
}

function show(id) {
  current = id;
  const it = state.items[id];
  const page = document.getElementById("page");
  if (!it) {
    page.innerHTML = `<div class="empty">${query.trim() ? "No note matches your search."
      : tab === "ready" ? "Nothing is ready for your approval." +
      (state.waiting.length ? " Items waiting for an audit can be read under the other tab." : "")
      : tab === "waiting" ? "Nothing is waiting for an audit." : "You haven't approved anything yet."}</div>`;
    updateActions(); renderList(); return;
  }
  const isReady = state.ready.includes(id), done = state.approved.includes(id);
  const status = state.sent_back.includes(id) ? `<span class="badge back">Sent back for re-audit</span>`
    : done ? `<span class="badge done">Approved now</span>`
    : state.earlier.includes(id) ? `<span class="badge done">Approved earlier</span>`
    : isReady ? `<span class="badge ready">Ready for you</span>`
    : `<span class="badge waiting">Waiting for an audit</span>`;
  const section = (name, cls = "") => it.sections[name]
    ? `<div class="card"><h3>${name}</h3><div class="${cls}">${markdown(it.sections[name])}</div></div>` : "";
  const links = it.links.length ? `<div class="card links"><h3>Uses</h3><ul>${it.links.map(l =>
    `<li>${state.items[l.id] ? `<a class="jump" data-id="${esc(l.id)}">${esc(l.title)}</a>` : esc(l.title)}
     <span class="kind">${l.type}, review ${esc(l.review)}</span></li>`).join("")}</ul></div>` : "";
  page.innerHTML = `
    <div class="crumbs">${esc(it.part)} · ${esc(it.chapter)}</div>
    <h2>${esc(it.title)}</h2>
    <div class="badges">${status}<span class="badge">${it.type}</span>
      ${it.label ? `<span class="badge">${esc(it.label)}${it.detail ? " (" + esc(it.detail) + ")" : ""}</span>` : ""}
      ${it.origin && it.origin !== "local" ? `<span class="badge">from ${esc(it.origin)}</span>` : ""}</div>
    ${section("Statement", "statement")}
    <div class="card"><h3>Lean</h3><pre>${esc(it.source || it.signature || it.declaration)}</pre>
      <div class="meta" style="margin-top:8px">${esc(it.declaration)}</div></div>
    <div class="card"><h3>Audit</h3>${it.audit_current ? "" :
      `<p><span class="badge waiting">For an earlier version</span> No audit is recorded for this
       exact statement. The latest written comparison is shown for reference.</p>`}
      <div class="verdict">${markdown(it.verdict)}</div>
      ${it.comparison ? `<details><summary>Read the written comparison</summary>
        <pre style="margin-top:10px">${esc(it.comparison)}</pre></details>` : ""}
      ${it.second ? `<div class="second"><h3>Codex's second opinion</h3>
        <p>${/FAIL/.test(it.second_verdict) ? `<span class="badge back">Disagrees</span> ` : ""}${esc(it.second_verdict || "No clear verdict.")}</p>
        <details><summary>Read Codex's comparison</summary>
        <pre style="margin-top:10px">${esc(it.second)}</pre></details></div>` : ""}
      ${it.second_allowed ? (state.second_asked.includes(id)
        ? `<p class="meta">Codex will give ${it.second ? "another" : "a"} second opinion: one run starts when you finish.</p>`
        : `<button id="second" class="second-ask">Ask Codex for ${it.second ? "another" : "a"} second opinion</button>`) : ""}</div>
    <div class="card"><h3>Your comment</h3>
      ${it.comments.map(c => `<div class="said"><div class="meta">${c.kind === "reaudit" ?
        "Sent back" : "Approved"} ${esc(c.date.slice(0, 10))}${c.current ? "" :
        " · earlier version"}</div>${markdown(c.comment)}</div>`).join("")}
      <textarea id="comment" placeholder="Optional with an approval. Needed to send it back: say what the auditor should check."></textarea>
    </div>
    ${section("Fidelity")}${section("References")}${section("Why it matters")}${section("Proof idea")}${links}
    <div class="meta">Note: ${esc(it.path)}<br>Fingerprint: ${esc(it.fingerprint)}</div>`;
  page.querySelectorAll(".jump").forEach(a => a.onclick = () => {
    const target = a.dataset.id;
    tab = state.ready.includes(target) ? "ready" : state.waiting.includes(target) ? "waiting"
      : state.earlier.includes(target) ? "earlier" : tab;
    setTab(tab, target);
  });
  const ask = document.getElementById("second");
  if (ask) ask.onclick = askSecond;
  typeset(page);
  document.querySelector("main").scrollTop = 0;
  updateActions(); renderList();
}

function updateActions() {
  const list = ids(), i = list.indexOf(current);
  const back = state.sent_back.includes(current);
  const ready = state.ready.includes(current) && !state.approved.includes(current) && !back;
  const button = document.getElementById("approve");
  button.disabled = !ready;
  document.getElementById("reaudit").disabled = !current || back ||
    ![...state.ready, ...state.waiting, ...state.earlier].includes(current);
  const why = !current ? "" : back ? "Sent back for a re-audit."
    : state.approved.includes(current) || state.earlier.includes(current) ? "Approved."
    : ready ? "" : "Can't be approved yet: it needs a current agent audit first.";
  document.getElementById("why").textContent = why;
  button.title = why;
  document.getElementById("prev").disabled = i <= 0;
  document.getElementById("skip").disabled = i < 0 || i >= list.length - 1;
}

function move(step) {
  const list = ids(), i = list.indexOf(current);
  if (i + step >= 0 && i + step < list.length) show(list[i + step]);
}

function nextUnapproved() {
  const rest = state.ready.filter(id => !state.approved.includes(id));
  const after = rest.find(id => state.ready.indexOf(id) > state.ready.indexOf(current));
  show(after || rest[0] || current);
}

async function approve() {
  if (document.getElementById("approve").disabled) return;
  const it = state.items[current];
  try {
    const comment = document.getElementById("comment").value.trim();
    const r = await call("/approve", {id: current, fingerprint: it.fingerprint, comment});
    state.approved = r.approved; state.sent_back = r.sent_back;
    if (comment) it.comments.push({kind: "human", comment, date: new Date().toISOString(), current: true});
    toast(`Approved: ${it.title}`);
    nextUnapproved();
  } catch (e) { toast(`Not approved: ${e.message}`); }
}

async function sendBack() {
  if (document.getElementById("reaudit").disabled) return;
  const it = state.items[current];
  const box = document.getElementById("comment");
  const comment = box.value.trim();
  if (!comment) { box.focus(); toast("Write what the auditor should check, then send it back."); return; }
  try {
    const r = await call("/reaudit", {id: current, fingerprint: it.fingerprint, comment});
    state.approved = r.approved; state.sent_back = r.sent_back;
    it.comments.push({kind: "reaudit", comment, date: new Date().toISOString(), current: true});
    toast(`Sent back for re-audit: ${it.title}`);
    show(current);
  } catch (e) { toast(`Not sent back: ${e.message}`); }
}

async function askSecond() {
  const it = state.items[current];
  try {
    const r = await call("/second", {id: current});
    state.second_asked = r.second_asked;
    toast(`Codex will be asked when you finish: ${it.title}`);
    show(current);
  } catch (e) { toast(`Not asked: ${e.message}`); }
}

async function finish() {
  await call("/finish", {});
  document.querySelector(".app").innerHTML = `<div class="empty" style="grid-column:1/-1">
    Finished, with ${state.approved.length} approved and ${state.sent_back.length} sent back${
    state.second_asked.length ? `, and Codex asked for ${state.second_asked.length} second opinion(s)` : ""}. The terminal is updating the notes, ledger and
    book. You can close this window.</div>`;
  document.querySelector(".actions").remove();
}

function setTab(name, focus) {
  tab = name;
  if (!focus && query) { query = ""; document.getElementById("search").value = ""; }
  document.getElementById("tab-ready").classList.toggle("on", name === "ready");
  document.getElementById("tab-waiting").classList.toggle("on", name === "waiting");
  document.getElementById("tab-earlier").classList.toggle("on", name === "earlier");
  show(focus || ids()[0]);
}

document.getElementById("tab-ready").onclick = () => setTab("ready");
document.getElementById("tab-waiting").onclick = () => setTab("waiting");
document.getElementById("tab-earlier").onclick = () => setTab("earlier");
document.getElementById("reaudit").onclick = sendBack;
document.getElementById("approve").onclick = approve;
document.getElementById("skip").onclick = () => move(1);
document.getElementById("prev").onclick = () => move(-1);
document.getElementById("finish").onclick = finish;
document.getElementById("search").oninput = e => {
  query = e.target.value;
  const list = ids();
  if (list.includes(current)) renderList(); else show(list[0]);
};
document.addEventListener("keydown", e => {
  if (e.metaKey || e.ctrlKey || e.altKey) return;
  if (e.target.tagName === "TEXTAREA" || e.target.tagName === "INPUT") {
    if (e.key === "Escape") e.target.blur();
    if (e.key === "Enter" && e.target.id === "search" && ids().length) show(ids()[0]);
    return;
  }
  if (e.key === "/") { e.preventDefault(); document.getElementById("search").focus(); return; }
  if (e.key === "c" || e.key === "C") { e.preventDefault(); document.getElementById("comment").focus(); }
  else if (e.key === "a" || e.key === "A") approve();
  else if (e.key === "ArrowRight" || e.key === "j") move(1);
  else if (e.key === "ArrowLeft" || e.key === "k") move(-1);
});

call("/data").then(d => {
  state = d;
  setTab(d.ready.length ? "ready" : (d.waiting.length ? "waiting" : "ready"));
  window.addEventListener("load", () => show(current));
});
</script>
</body>
</html>
"""
