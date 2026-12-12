"""Build one page that shows every entry of the library in the same short form: the atlas.

  py.sh features/atlas.py [--out PATH]

The page is for a reader who has no time to open each entry. Part 1 is a table of the
17 moves: what each move is (the text of protocol.md), how many entries use it, the
usual number of children, and one typical entry. Part 2 has one card for each entry:
the intent, the parent statement, each child statement with the way it was closed,
the claim of the entry that names the most children with the latest verdict on it,
and one bar for each declaration that shows its length in source lines.

Reads protocol.md (the definitions of the moves), entries/<id>/entry.json,
features/graph-features.jsonl (line counts and citation counts, written by
feature_graph.py) and checks/<id>.json (the latest verdict on claim 1). Statements are
copied from entry.json by code; nothing is retyped. Writes one self-contained HTML
file, by default features/atlas.html, which opens in a browser without a server.

The page is a pure function of its inputs: no clock, no network. It is generated, so
it is git-ignored; rebuild it after entries change or after feature_graph.py --all.
Standard library only.
"""
from __future__ import annotations

import argparse
import html
import json
import re
import statistics
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))   # library/tools, for the two modules below
from common import ENTRIES, LIB, MOVES, read_json  # noqa: E402
from record_verdict import latest  # noqa: E402

FEATURES = LIB / "features"
STATUS_RANK = {"accepted": 0, "verified": 1, "draft": 2, "flagged": 3, "deprecated": 4}
PROVERS = ["lean", "rocq", "isabelle"]
_CODE = re.compile(r"`([^`\n]+)`")
_MOVE_ROW = re.compile(r"\|\s*`([a-z-]+)`\s*\|\s*([^|]+?)\s*\|")


def esc(s) -> str:
    return html.escape(str(s), quote=True)


def prose(s) -> str:
    """Escaped text in which `code` spans become <code> elements."""
    return _CODE.sub(lambda m: f"<code>{m.group(1)}</code>", esc(s or ""))


def num(x) -> str:
    if x is None:
        return "n/a"
    return str(int(x)) if float(x).is_integer() else f"{x:.1f}"


def median(xs):
    xs = [x for x in xs if x is not None]
    return statistics.median(xs) if xs else None


def move_definitions() -> dict[str, str]:
    """The 'What it is' column of the moves table of protocol.md."""
    out: dict[str, str] = {}
    for line in (LIB / "protocol.md").read_text(encoding="utf-8").splitlines():
        m = _MOVE_ROW.match(line)
        if m and m.group(1) in MOVES:
            out.setdefault(m.group(1), m.group(2))
    missing = [m for m in MOVES if m not in out]
    if missing:
        raise SystemExit(f"protocol.md gives no definition for: {', '.join(missing)}")
    return out


def scale_of(e: dict) -> str:
    return (e.get("shape") or {}).get("scale", "tactic")


def lines_of(e: dict, f: dict | None) -> tuple[int | None, list]:
    """Lines of the parent and of each child: from the feature record, else from the entry's shape."""
    n = len(e["children"])
    shape = e.get("shape") or {}
    f = f or {}
    parent = f.get("parent_lines") or shape.get("glue_lines")
    kids = f.get("child_lines")
    if not kids or len(kids) != n or not any(kids):
        recorded = shape.get("child_lines") or []
        kids = recorded if len(recorded) == n else [None] * n
    return parent, list(kids)


def typical(es: list[dict]) -> dict:
    """The entry shown for a move in part 1. Rule: best status first; then theorem scale before
    tactic scale; then the number of children nearest to the median of the move; then the shortest
    intent; then the id."""
    cand = [e for e in es if e["kind"] == "instance" and e.get("parent") and len(e["children"]) >= 2] or es
    best = min(STATUS_RANK[e["status"]] for e in cand)
    cand = [e for e in cand if STATUS_RANK[e["status"]] == best]
    mid = statistics.median(len(e["children"]) for e in es)
    return min(cand, key=lambda e: (scale_of(e) != "theorem", abs(len(e["children"]) - mid), len(e.get("intent") or ""), e["id"]))


def split_claim(e: dict) -> dict:
    """The claim shown on a card: the one that names the most children; the earliest one on a tie,
    so the first claim when no claim names a child."""
    kids = [c["name"] for c in e["children"] if c.get("name")]
    return max(e["claims"], key=lambda c: sum(1 for k in kids if k in (c.get("claim") or "")))


def glyph(parent, kids: list, w: int = 46, h: int = 32) -> str:
    """A small picture of one entry: one bar for the parent, one bar below it for each child.
    The width of a bar is the number of source lines, on one scale inside the picture."""
    known = [x for x in [parent, *kids] if x]
    if not known:
        return (f'<svg class="glyph" viewBox="0 0 {w} {h}" width="{w}" height="{h}" aria-hidden="true">'
                f'<rect class="gn" x="0.5" y="0.5" width="{w - 1}" height="{h - 1}" rx="2"/></svg>')
    top = max(known)
    out = [f'<svg class="glyph" viewBox="0 0 {w} {h}" width="{w}" height="{h}" aria-hidden="true">']
    out.append(f'<rect class="{"gp" if parent else "gu"}" x="0" y="0" width="{max(2.0, w * (parent or 0) / top):.1f}" height="5" rx="1"/>')
    rows = len(kids)
    if rows:
        avail = h - 7
        rh = max(1.0, min(3.0, (avail - (rows - 1)) / rows))
        gap = 1.0 if rows * rh + (rows - 1) <= avail else max(0.2, (avail - rows * rh) / max(rows - 1, 1))
        y = 7.0
        for x in kids:
            out.append(f'<rect class="{"gc" if x else "gu"}" x="0" y="{y:.1f}" width="{max(2.0, w * (x or 0) / top):.1f}" height="{rh:.1f}"/>')
            y += rh + gap
    out.append("</svg>")
    return "".join(out)


def statement(s: str | None) -> str:
    if not s:
        return '<p class="quiet">The entry records no statement here.</p>'
    s = s.rstrip("\n")
    rows = s.split("\n")
    if len(rows) <= 8 and len(s) <= 700:
        return f'<pre class="stmt">{esc(s)}</pre>'
    head = "\n".join(rows[:5])[:500]
    return (f'<pre class="stmt head">{esc(head)} …</pre>'
            f'<details class="long"><summary>Show the full statement ({len(rows)} lines)</summary>'
            f'<pre class="stmt">{esc(s)}</pre></details>')


def bar(x, top, cls: str) -> str:
    if not x or not top:
        return '<span class="lines quiet">no line count</span><span class="bar"></span>'
    return (f'<span class="lines">{x} lines</span>'
            f'<span class="bar"><i class="{cls}" style="width:{max(2.0, 100 * x / top):.1f}%"></i></span>')


def card(e: dict, f: dict | None, is_typical: bool) -> str:
    parent, kids = lines_of(e, f)
    top = max([x for x in [parent, *kids] if x], default=None)
    f = f or {}
    cites = f.get("child_cite_counts") or []
    others = f.get("child_other_users") or []
    lang = e["language"]
    site = next((s for s in e["sites"] if s.get("role") == "parent"), None)
    names = [(e.get("parent") or {}).get("name") or ""] + [c.get("name") or "" for c in e["children"]]
    text = " ".join([e["title"], e["id"], e["source"]["source_id"], *names]).lower()
    out = [f'<article class="card" id="{esc(e["id"])}" data-lang="{lang if lang in PROVERS else "other"}" '
           f'data-status="{esc(e["status"])}" data-text="{esc(text)}">']
    chips = [lang, e["status"], f"{scale_of(e)} scale", f'source: {e["source"]["source_id"]}']
    if e["kind"] != "instance":
        chips.insert(0, e["kind"])
    if is_typical:
        chips.insert(0, "typical for this move")
    out.append(f'<header><h3>{prose(e["title"])}</h3><p class="chips">'
               + "".join(f"<span>{esc(c)}</span>" for c in chips) + "</p></header>")
    out.append(f'<p class="intent">{prose(e.get("intent"))}</p>')

    out.append('<div class="tree">')
    p = e.get("parent") or {}
    if p:
        out.append('<div class="node"><div class="nhead"><span class="tag tp">parent</span>'
                   f'<code class="name">{esc(p.get("name") or "(no name)")}</code><span class="facts"></span>{bar(parent, top, "bp")}</div>'
                   f'{statement(p.get("statement"))}</div>')
    else:
        out.append('<p class="quiet">This entry has no parent statement. It describes a method, not one proof.</p>')
    if e["children"]:
        out.append('<ol class="kids">')
        for i, c in enumerate(e["children"]):
            facts = []
            if i < len(cites) and cites[i]:
                facts.append(f"cited {cites[i]}×")
            if i < len(others) and others[i]:
                facts.append(f"used by {others[i]} other{'s' if others[i] != 1 else ''}")
            if c.get("subgoal"):
                facts.append("a goal inside the parent's proof")
            fact = f'<span class="facts">{esc(" · ".join(facts))}</span>' if facts else '<span class="facts"></span>'
            out.append(f'<li class="node"><div class="nhead"><span class="tag tc">child {i + 1}</span>'
                       f'<code class="name">{esc(c.get("name") or "(no name)")}</code>{fact}{bar(kids[i], top, "bc")}</div>'
                       f'{statement(c.get("statement"))}')
            if c.get("closed_by"):
                out.append(f'<p class="closed"><b>Closed by:</b> {prose(c["closed_by"])}</p>')
            out.append("</li>")
        out.append("</ol>")
    out.append("</div>")

    if e["claims"]:
        c1 = split_claim(e)
        verdict = (latest(e["id"]).get(("claim", str(c1.get("n")))) or {}).get("value", "unverified")
        out.append(f'<p class="glue"><b>What the entry claims about the split</b> '
                   f'<span class="verdict v-{esc(verdict)}">claim {esc(c1.get("n"))}, {esc(verdict)}</span><br>{prose(c1.get("claim"))}</p>')
    a = e.get("applicability") or {}
    rows = [(k, a.get(key)) for k, key in (("Shape of the goal", "goal_shape"), ("Use it when", "use_when"), ("Do not use it when", "avoid_when")) if a.get(key)]
    if rows:
        out.append('<details class="apply"><summary>When to use this move, and when not</summary><dl>'
                   + "".join(f"<dt>{k}</dt><dd>{prose(v)}</dd>" for k, v in rows) + "</dl></details>")
    links = [f'<a href="../entries/{esc(e["id"])}/README.md">README of the entry</a>']
    if site and site.get("permalink"):
        links.append(f'<a href="{esc(site["permalink"])}" rel="noopener">parent in the source</a>')
    out.append(f'<p class="links"><code>entries/{esc(e["id"])}</code> · ' + " · ".join(links) + "</p></article>")
    return "".join(out)


CSS = """
:root {
  --plane: #f9f9f7; --surface: #fcfcfb; --raised: #ffffff;
  --ink: #0b0b0b; --ink-2: #52514e; --muted: #898781; --hair: #e1e0d9; --axis: #c3c2b7;
  --role-parent: #2a78d6; --role-child: #eb6834; --good: #006300; --bad: #c22f2f;
  --font-ui: "IBM Plex Sans", system-ui, -apple-system, "Segoe UI", sans-serif;
  --font-code: "IBM Plex Mono", ui-monospace, "Cascadia Mono", Consolas, monospace;
}
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) {
    --plane: #0d0d0d; --surface: #1a1a19; --raised: #222221;
    --ink: #f0efec; --ink-2: #c3c2b7; --muted: #898781; --hair: #2c2c2a; --axis: #45453f;
    --role-parent: #3987e5; --role-child: #d95926; --good: #0ca30c; --bad: #e66767; color-scheme: dark;
  }
}
:root[data-theme="dark"] {
  --plane: #0d0d0d; --surface: #1a1a19; --raised: #222221;
  --ink: #f0efec; --ink-2: #c3c2b7; --muted: #898781; --hair: #2c2c2a; --axis: #45453f;
  --role-parent: #3987e5; --role-child: #d95926; --good: #0ca30c; --bad: #e66767; color-scheme: dark;
}
* { box-sizing: border-box; }
[hidden] { display: none !important; }
body { margin: 0; background: var(--plane); color: var(--ink); font-family: var(--font-ui); font-size: 14px; line-height: 1.5;
  padding: 24px max(16px, env(safe-area-inset-right, 0px)) 56px max(16px, env(safe-area-inset-left, 0px)); }
main { max-width: 1040px; margin: 0 auto; }
h1, h2, h3 { margin: 0; font-weight: 600; text-wrap: balance; }
h1 { font-size: 24px; letter-spacing: -0.01em; }
h2 { font-size: 19px; margin-top: 44px; }
h3 { font-size: 15px; line-height: 1.35; }
p { margin: 0; }
a { color: inherit; text-decoration-color: var(--axis); text-underline-offset: 2px; }
a:hover { text-decoration-color: var(--ink); }
code, pre { font-family: var(--font-code); font-size: 12.5px; }
:focus-visible { outline: 2px solid var(--ink); outline-offset: 2px; }
.lede { color: var(--ink-2); max-width: 76ch; margin-top: 8px; }
.quiet { color: var(--muted); }
.how { margin: 18px 0 0; padding: 14px 16px; background: var(--surface); border: 1px solid var(--hair); border-radius: 8px; max-width: 86ch; }
.how ul { margin: 6px 0 0; padding-left: 18px; color: var(--ink-2); }
.how li + li { margin-top: 4px; }
.sw { display: inline-block; width: 22px; height: 6px; border-radius: 0 3px 3px 0; vertical-align: middle; margin-right: 4px; }
.sw.p { background: var(--role-parent); } .sw.c { background: var(--role-child); }

.scroll { overflow-x: auto; margin-top: 12px; border: 1px solid var(--hair); border-radius: 8px; background: var(--surface); }
table { border-collapse: collapse; width: 100%; min-width: 820px; font-variant-numeric: tabular-nums; }
th, td { text-align: left; vertical-align: top; padding: 8px 10px; border-bottom: 1px solid var(--hair); }
tr:last-child td { border-bottom: 0; }
th { font-size: 11px; letter-spacing: 0.05em; text-transform: uppercase; color: var(--muted); font-weight: 500; vertical-align: bottom; }
td.n, th.n { text-align: right; }
td.n { white-space: nowrap; }
th.n { max-width: 124px; }
td.what { color: var(--ink-2); min-width: 190px; }
td.ex { min-width: 230px; }
td.ex a { display: flex; gap: 10px; align-items: flex-start; text-decoration: none; }
td.ex span { text-decoration: underline; text-decoration-color: var(--axis); text-underline-offset: 2px; }

.tools { position: sticky; top: 0; z-index: 2; display: flex; flex-wrap: wrap; gap: 10px; align-items: center; margin-top: 16px; padding: 10px 0;
  background: var(--plane); border-bottom: 1px solid var(--hair); }
.tools input, .tools select { font: inherit; color: inherit; padding: 6px 8px; background: var(--surface); border: 1px solid var(--axis); border-radius: 4px; }
.tools input { flex: 1 1 240px; min-width: 0; }
#count { color: var(--muted); font-size: 12.5px; font-variant-numeric: tabular-nums; }

.move > .def { color: var(--ink-2); max-width: 80ch; margin-top: 4px; }
.glyphs { display: flex; flex-wrap: wrap; gap: 8px; margin: 12px 0 4px; }
.glyphs a { display: block; padding: 4px; border: 1px solid var(--hair); border-radius: 4px; background: var(--surface); line-height: 0; }
.glyphs a:hover { border-color: var(--ink-2); }
.glyphs a.off { opacity: 0.25; }
.glyph { display: block; }
.gp { fill: var(--role-parent); } .gc { fill: var(--role-child); } .gu { fill: var(--axis); }
.gn { fill: none; stroke: var(--axis); stroke-dasharray: 2 2; }

.card { margin-top: 16px; padding: 16px 18px; background: var(--raised); border: 1px solid var(--hair); border-radius: 8px; scroll-margin-top: 64px; }
.card:target { border-color: var(--ink-2); }
.chips { display: flex; flex-wrap: wrap; gap: 6px; margin-top: 6px; }
.chips span { font-size: 11.5px; color: var(--ink-2); padding: 1px 7px; border: 1px solid var(--hair); border-radius: 999px; background: var(--surface); }
.intent { margin-top: 10px; max-width: 86ch; }
.tree { margin-top: 14px; }
.kids { list-style: none; margin: 10px 0 0 4px; padding: 0 0 0 14px; border-left: 2px solid var(--axis); display: grid; gap: 12px; }
.nhead { display: grid; grid-template-columns: auto minmax(0, 1fr) auto auto 150px; gap: 4px 10px; align-items: center; }
.tag { font-size: 11px; letter-spacing: 0.05em; text-transform: uppercase; color: var(--ink-2); white-space: nowrap; }
.tag::before { content: ""; display: inline-block; width: 8px; height: 8px; border-radius: 2px; margin-right: 6px; }
.tp::before { background: var(--role-parent); } .tc::before { background: var(--role-child); }
.name { font-weight: 500; overflow-wrap: anywhere; }
.facts, .lines { font-size: 12px; color: var(--ink-2); white-space: nowrap; font-variant-numeric: tabular-nums; }
.lines { text-align: right; }
.bar { display: block; height: 8px; }
.bar i { display: block; height: 8px; border-radius: 0 4px 4px 0; }
.bp { background: var(--role-parent); } .bc { background: var(--role-child); }
@media (max-width: 720px) { .nhead { grid-template-columns: auto minmax(0, 1fr) auto; } .nhead .facts { grid-column: 1 / -1; } .nhead .bar { grid-column: 1 / -1; } }
pre.stmt { margin: 6px 0 0; padding: 8px 10px; background: var(--surface); border: 1px solid var(--hair); border-radius: 6px; white-space: pre-wrap; overflow-wrap: anywhere; line-height: 1.45; }
.node:has(> details.long[open]) > pre.head { display: none; }
details { margin-top: 6px; }
summary { cursor: pointer; color: var(--ink-2); font-size: 12.5px; }
.closed { margin-top: 6px; color: var(--ink-2); max-width: 90ch; }
.closed b, .glue b { color: var(--ink); font-weight: 600; }
.glue { margin-top: 14px; padding-top: 12px; border-top: 1px solid var(--hair); max-width: 92ch; color: var(--ink-2); }
.verdict { font-size: 11.5px; padding: 1px 7px; border: 1px solid var(--hair); border-radius: 999px; margin-left: 6px; color: var(--ink-2); }
.verdict.v-verified { border-color: var(--good); color: var(--good); }
.verdict.v-refuted { border-color: var(--bad); color: var(--bad); }
.apply dl { margin: 8px 0 0; display: grid; grid-template-columns: max-content minmax(0, 1fr); gap: 6px 14px; max-width: 96ch; }
.apply dt { color: var(--muted); font-size: 12px; } .apply dd { margin: 0; color: var(--ink-2); }
@media (max-width: 720px) { .apply dl { grid-template-columns: minmax(0, 1fr); } }
.links { margin-top: 12px; font-size: 12.5px; color: var(--muted); overflow-wrap: anywhere; }
"""

JS = """
(function () {
  var q = document.getElementById('q'), lang = document.getElementById('lang'), status = document.getElementById('status');
  var cards = Array.prototype.slice.call(document.querySelectorAll('.card'));
  function apply() {
    var t = q.value.trim().toLowerCase(), n = 0;
    cards.forEach(function (c) {
      var ok = (!t || c.dataset.text.indexOf(t) >= 0) && (!lang.value || c.dataset.lang === lang.value) && (!status.value || c.dataset.status === status.value);
      c.hidden = !ok; if (ok) n += 1;
    });
    document.querySelectorAll('.glyphs a').forEach(function (a) {
      a.classList.toggle('off', document.getElementById(a.getAttribute('href').slice(1)).hidden);
    });
    document.querySelectorAll('section.move').forEach(function (s) {
      s.querySelector('.empty').hidden = !!s.querySelector('.card:not([hidden])');
    });
    document.getElementById('count').textContent = n + ' of ' + cards.length + ' entries shown';
  }
  [q, lang, status].forEach(function (el) { el.addEventListener('input', apply); });
  apply();
})();
"""

HOW = """
<div class="how"><h3>How to read a card</h3><ul>
<li>The <b>parent</b> is the statement that the authors wanted to prove. The <b>children</b> are statements that the authors
proved separately; the proof of the parent uses them.</li>
<li>Each bar shows the length of one declaration in source lines, statement and proof together:
<span class="sw p"></span>parent, <span class="sw c"></span>child. All bars of one card use the same scale. If the bar of the
parent is the longest, most of the work is in the step that joins the children. If the bars of the children are longer, most of
the work is in the lemmas. At tactic scale a child is a step inside the proof of the parent, so the bar of the parent includes
the lines of that child.</li>
<li>"cited 2×" means that the proof of the parent names this child two times. "used by 3 others" means that three other
declarations in the copied files also use this child.</li>
<li>"Closed by" says how the authors proved the child. The harvest analyst wrote this text.</li>
<li>"What the entry claims about the split" shows one claim of the entry: the claim that names the largest number of
children, or the first claim if no claim names a child. The label gives the number of the claim and the latest verdict of
the verifier on it.</li>
<li>The small pictures above the cards of a move show the same bars for every entry of that move, so that you can compare
shapes. Select a picture to go to its card. A grey bar or a dashed box means that the entry has no line count.</li>
<li>Line counts and citation counts are computed from the source text by <code>feature_graph.py</code>. Where that tool has no
count, the page uses the count that the entry records.</li>
</ul></div>
"""


def build() -> tuple[str, dict]:
    defs = move_definitions()
    flat = {}
    for line in (FEATURES / "graph-features.jsonl").read_text(encoding="utf-8").splitlines():
        r = json.loads(line)
        flat[r["id"]] = r
    entries = [read_json(d / "entry.json") for d in sorted(ENTRIES.iterdir()) if (d / "entry.json").exists()]
    by: dict[str, list[dict]] = {m: [] for m in MOVES}
    for e in entries:
        by[e["move"]].append(e)

    rows, sections = [], []
    for m in MOVES:
        es = by[m]
        if not es:
            continue
        es.sort(key=lambda e: (STATUS_RANK[e["status"]], scale_of(e) != "theorem", e["id"]))
        shown = typical(es)
        langs = Counter(e["language"] if e["language"] in PROVERS else "other" for e in es)
        sized = [lines_of(e, flat.get(e["id"])) for e in es]
        med_kids = median([len(e["children"]) for e in es if e["children"]])
        med_parent = median([p for p, _ in sized])
        med_child = median([sum(k) for _, k in sized if k and all(k)])
        sp, sk = lines_of(shown, flat.get(shown["id"]))
        rows.append(
            f'<tr><td><a href="#move-{m}"><code>{m}</code></a></td><td class="what">{prose(defs[m])}</td>'
            f'<td class="n">{len(es)}</td>'
            f'<td class="n">{langs["lean"]} / {langs["rocq"]} / {langs["isabelle"]} / {langs["other"]}</td>'
            f'<td class="n">{num(med_kids)}</td><td class="n">{num(med_parent)} / {num(med_child)}</td>'
            f'<td class="ex"><a href="#{esc(shown["id"])}">{glyph(sp, sk)}<span>{prose(shown["title"])}</span></a></td></tr>')
        strip = "".join(
            f'<a href="#{esc(e["id"])}" title="{esc(e["title"])}" aria-label="{esc(e["title"])}">{glyph(*lines_of(e, flat.get(e["id"])))}</a>'
            for e in es)
        cards = "".join(card(e, flat.get(e["id"]), e is shown) for e in [shown] + [e for e in es if e is not shown])
        sections.append(
            f'<section class="move" id="move-{m}"><h2><code>{m}</code> <span class="quiet">· {len(es)} entries</span></h2>'
            f'<p class="def">{prose(defs[m])}</p><div class="glyphs">{strip}</div>'
            f'<p class="empty quiet" hidden>No entry of this move matches the filter.</p>{cards}</section>')

    n = len(entries)
    status = Counter(e["status"] for e in entries)
    page = (
        '<!doctype html>\n<html lang="en">\n<head>\n<meta charset="utf-8">\n'
        '<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">\n'
        '<title>Decomposition Atlas</title>\n'
        '<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=IBM+Plex+Mono:wght@400;500&family=IBM+Plex+Sans:wght@400;500;600&display=swap">\n'
        f'<style>{CSS}</style>\n</head>\n<body>\n<main>\n'
        '<h1>Decomposition Atlas</h1>\n'
        f'<p class="lede">Each entry of the library records one decomposition: a parent statement, the child statements that '
        f'its authors proved first, and the step that joins them. This page shows all {n} entries in the same short form. '
        f'Part 1 is a table of the {len(rows)} moves. Part 2 has one card for each entry, grouped by move.</p>\n'
        f'{HOW}\n'
        '<h2>Part 1. The moves</h2>\n'
        '<p class="lede">A move is the way in which the proof of the parent combines the children. The text in the second '
        'column is the definition from <code>protocol.md</code>. The typical entry of a move is chosen by a rule: the best '
        'status first, then theorem scale before tactic scale, then the number of children nearest to the median of the '
        'move, then the shortest intent.</p>\n'
        '<div class="scroll"><table><thead><tr><th>Move</th><th>What it is</th><th class="n">Entries</th>'
        '<th class="n">Lean / Rocq / Isabelle / other</th><th class="n">Children (median)</th>'
        '<th class="n">Lines: parent / all children (medians)</th><th>A typical entry</th></tr></thead><tbody>\n'
        + "\n".join(rows) + '\n</tbody></table></div>\n'
        '<h2>Part 2. One card for each entry</h2>\n'
        '<div class="tools"><input id="q" type="search" placeholder="Filter by title, source, or name of a declaration" aria-label="Filter the entries">'
        '<select id="lang" aria-label="Language"><option value="">All languages</option><option value="lean">Lean</option>'
        '<option value="rocq">Rocq</option><option value="isabelle">Isabelle</option><option value="other">Other</option></select>'
        '<select id="status" aria-label="Status"><option value="">All statuses</option>'
        + "".join(f'<option value="{s}">{s} ({status[s]})</option>' for s in STATUS_RANK if status[s])
        + '</select><span id="count"></span></div>\n'
        + "\n".join(sections)
        + f'\n</main>\n<script>{JS}</script>\n</body>\n</html>\n')
    return page, {"entries": n, "moves": len(rows)}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", type=Path, default=FEATURES / "atlas.html", help="the page")
    a = ap.parse_args()
    page, meta = build()
    a.out.write_text(page, encoding="utf-8", newline="\n")
    print(f"wrote {a.out}: {meta['entries']} entries, {meta['moves']} moves, {a.out.stat().st_size / 1e6:.2f} MB")


if __name__ == "__main__":
    main()
