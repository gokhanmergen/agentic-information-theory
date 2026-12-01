#!/usr/bin/env python3
"""Dependency-free static site generator:
  problems/ + lean/ + attempts/ + solved_catalog.py -> site/.

Generates BOTH sister catalogs under one site:
  - Open Problems in Information Theory (site/index.html, site/problems/<id>.html)
  - Solved Problems in Information Theory: Lean Proofs (site/solved/index.html, site/solved/<id>.html)
with automatic bidirectional links between open problems, classical Lean proofs, and
machine-checked problem certificates in lean/InfoTheory/Known/Certificates/.

Python 3 stdlib only. Markdown subset: #-#### headings, paragraphs, -/* and
numbered lists, > blockquotes, ``` fenced code, | tables, **bold**, *italic*,
`code`, [text](url), horizontal rules. $...$ / $$...$$ are passed through
untouched for MathJax.
"""
import datetime
import html
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

from solved_catalog import SOLVED_CATEGORY_LABELS, SOLVED_THEOREMS

ROOT = Path(__file__).parent
SITE = ROOT / "site"
LEAN_SOLUTIONS_DIR = ROOT / "lean" / "InfoTheory" / "Solutions"
LEAN_CERTS_DIR = ROOT / "lean" / "InfoTheory" / "Known" / "Certificates"


def _resolve_git_ref():
    try:
        sha = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, stderr=subprocess.DEVNULL
        ).decode("utf-8").strip()
        if re.fullmatch(r"[0-9a-f]{7,40}", sha):
            return sha
    except Exception:
        pass
    env_sha = os.environ.get("GITHUB_SHA", "").strip()
    if re.fullmatch(r"[0-9a-f]{7,40}", env_sha):
        return env_sha
    return "main"


GITHUB_REF = _resolve_git_ref()
GITHUB_BLOB = f"https://github.com/gokhanmergen/information-theory-problems/blob/{GITHUB_REF}"

STATUS_LABELS = {
    "open": "open",
    "partially-solved": "partially solved",
    "solved": "solved",
}

STATUS_DESCRIPTIONS = {
    "open": "Nobody has solved this yet.",
    "partially-solved": "Important special cases are settled, but the full question is still open.",
    "solved": "This problem has been solved; it stays in the catalog for reference.",
}

# key -> (badge label, plain-language explanation shown in tooltips, banners and the guide)
FORMAL_STATUS_META = {
    "statement-false": (
        "Lean statement false",
        "The Lean version of this problem turned out to be false as written. That is a mistake in "
        "how the problem was formalized, not a solution: the real mathematical question is still "
        "open, and a corrected Lean statement is pending.",
    ),
    "statement-true": (
        "Lean statement already known",
        "The Lean version of this problem, as written, follows from results already in the "
        "literature, so it does not capture what is actually open. The notes below explain the gap.",
    ),
    "proved": (
        "Lean proof",
        "The Lean statement has a machine-checked proof. The broader problem described on this "
        "page may still be partly open; the notes below say how much is settled.",
    ),
    "disproved": (
        "Lean disproof",
        "The Lean statement has a machine-checked disproof (a proof that it is false). The broader "
        "problem described on this page may still be partly open; the notes below say how much is settled.",
    ),
    "claimed-resolved": (
        "claimed solved",
        "A recent preprint claims to solve this problem. The claim has not yet been independently "
        "verified or peer reviewed.",
    ),
    "expected-false": (
        "expected false",
        "Still open, but experts or heuristics suggest the answer will turn out to be negative.",
    ),
}

CATEGORY_LABELS = {
    "entropy-inequalities": "Entropy Inequalities & Geometry",
    "channel-capacity": "Channel Capacity & Synchronization",
    "network-info-theory": "Network Information Theory",
    "source-coding": "Source Coding & Compression",
    "zero-error": "Zero-Error & Graph Capacity",
    "coding-theory": "Coding Theory & Bounds",
    "network-coding": "Network Coding & Storage",
    "quantum-info": "Quantum Information Theory",
    "security-privacy": "Security, Privacy & Secrecy",
    "statistical-info-theory": "Statistical Info Theory & Testing",
}

PAPER_CATEGORY_LABELS = {
    **CATEGORY_LABELS,
    "methodology": "Formal Methods & Methodology",
}

# key -> (badge label, sort rank, plain-language explanation)
PAPER_STATUS_META = {
    "t-it-ready": (
        "T-IT ready",
        0,
        "Standalone IEEE Transactions on Information Theory draft verified across multiple review rounds; pending final human author verification and sign-off.",
    ),
    "major-update": (
        "major update",
        1,
        "Contains strong mathematics, but requires specific blocking updates (such as full-text primary-literature verification) before IEEE T-IT submission.",
    ),
    "technical-note": (
        "note / other venue",
        2,
        "Mathematically sound expository note, verification report, or formal-methods manuscript outside IEEE T-IT scope.",
    ),
    "archive-or-delete": (
        "archive / delete",
        3,
        "Fatal IEEE T-IT scope, novelty, or superseding weakness documented in the peer review; retained for archival record or pending deletion.",
    ),
    "unreviewed": (
        "unreviewed",
        4,
        "Manuscript has not yet undergone structured editorial review.",
    ),
}


def fail(msg):
    sys.exit(f"build error: {msg}")


def parse_frontmatter(path):
    text = path.read_text(encoding="utf-8")
    if not text.startswith("---"):
        fail(f"{path}: missing frontmatter")
    try:
        _, fm, body = text.split("---", 2)
    except ValueError:
        fail(f"{path}: unterminated frontmatter")
    meta = {}
    for line in fm.strip().splitlines():
        if not line.strip() or line.strip().startswith("#"):
            continue
        if ":" not in line:
            fail(f"{path}: bad frontmatter line: {line!r}")
        key, _, val = line.partition(":")
        val = val.strip()
        if len(val) >= 2 and val[0] == val[-1] and val[0] in "\"'":
            val = val[1:-1]
        elif val.startswith("[") and val.endswith("]"):
            val = [v.strip() for v in val[1:-1].split(",") if v.strip()]
        meta[key.strip()] = val
    return meta, body.strip()


# ---------------------------------------------------------------- markdown

def _protect(body, store):
    def stash(m):
        store.append(m.group(0))
        return f"\x00{len(store) - 1}\x00"

    body = re.sub(r"```.*?```", stash, body, flags=re.S)      # fenced code
    body = re.sub(r"\$\$.*?\$\$", stash, body, flags=re.S)    # display math
    body = re.sub(r"(?<!\$)\$(?!\$).+?(?<!\$)\$(?!\$)", stash, body)  # inline math
    body = re.sub(r"`[^`\n]+`", stash, body)                  # inline code
    return body


def _restore(text, store):
    def unstash(m):
        raw = store[int(m.group(1))]
        if raw.startswith("```"):
            code = raw.strip("`\n")
            code = code.split("\n", 1)[1] if "\n" in code else ""
            return f"<pre><code>{html.escape(code)}</code></pre>"
        if raw.startswith("`"):
            return f"<code>{html.escape(raw[1:-1])}</code>"
        return html.escape(raw)  # math: escaped text, MathJax reads DOM text

    return re.sub(r"\x00(\d+)\x00", unstash, text)


def _inline(text):
    def _link(m):
        label, url = m.group(1), m.group(2)
        if url.startswith("file://"):
            fail(f"local file:// URL is forbidden in public site content: {url!r}")
        return f'<a href="{url}">{label}</a>'
    text = re.sub(r"\[([^\]]+)\]\(([^)\s]+)\)", _link, text)
    text = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", text)
    text = re.sub(r"(?<!\*)\*([^*\n]+)\*(?!\*)", r"<em>\1</em>", text)
    return text


def slugify(text):
    text = re.sub(r"<[^>]+>", "", text)
    text = html.unescape(text).lower()
    text = re.sub(r"[^a-z0-9]+", "-", text).strip("-")
    return text or "section"


def md_to_html(body, used_ids=None):
    if used_ids is None:
        used_ids = set()
    store = []
    body = _protect(body, store)
    body = html.escape(body, quote=False)
    out, i = [], 0
    lines = body.split("\n")
    n = len(lines)
    while i < n:
        line = lines[i]
        s = line.strip()
        if not s:
            i += 1
            continue
        if re.fullmatch(r"-{3,}", s):
            out.append("<hr>")
            i += 1
        elif s.startswith("#"):
            level = len(s) - len(s.lstrip("#"))
            inner = _inline(s[level:].strip())
            if level in (2, 3):
                hid = slugify(_restore(inner, store))
                base, k = hid, 2
                while hid in used_ids:
                    hid, k = f"{base}-{k}", k + 1
                used_ids.add(hid)
                out.append(f'<h{level} id="{hid}">{inner}</h{level}>')
            else:
                out.append(f"<h{level}>{inner}</h{level}>")
            i += 1
        elif s.startswith("|"):
            rows = []
            while i < n and lines[i].strip().startswith("|"):
                cells = [c.strip() for c in lines[i].strip().strip("|").split("|")]
                if not all(re.fullmatch(r":?-+:?", c) for c in cells):
                    rows.append(cells)
                i += 1
            thead = "".join(f"<th>{_inline(c)}</th>" for c in rows[0])
            tbody = "".join(
                "<tr>" + "".join(f"<td>{_inline(c)}</td>" for c in r) + "</tr>"
                for r in rows[1:]
            )
            out.append(
                f'<div class="tablewrap"><table><thead><tr>{thead}</tr></thead>'
                f"<tbody>{tbody}</tbody></table></div>"
            )
        elif s.startswith("&gt;"):
            quote = []
            while i < n and lines[i].strip().startswith("&gt;"):
                quote.append(lines[i].strip()[4:].strip())
                i += 1
            out.append(f"<blockquote><p>{_inline(' '.join(quote))}</p></blockquote>")
        elif re.match(r"^[-*] ", s) or re.match(r"^\d+\. ", s):
            ordered = bool(re.match(r"^\d+\. ", s))
            start = int(re.match(r"^(\d+)\. ", s).group(1)) if ordered else 1
            items, current = [], None
            pat = r"^\d+\. " if ordered else r"^[-*] "
            while i < n:
                ls = lines[i].strip()
                if re.match(pat, ls):
                    if current is not None:
                        items.append(current)
                    current = re.sub(pat, "", ls)
                elif ls and lines[i].startswith((" ", "\t")):
                    current += " " + ls  # continuation line
                else:
                    break
                i += 1
            items.append(current)
            tag = "ol" if ordered else "ul"
            attr = f' start="{start}"' if ordered and start != 1 else ""
            out.append(
                f"<{tag}{attr}>" + "".join(f"<li>{_inline(it)}</li>" for it in items) + f"</{tag}>"
            )
        else:
            para = []
            while i < n and lines[i].strip() and not re.match(
                r"^(#|\||&gt;|[-*] |\d+\. |-{3,}$)", lines[i].strip()
            ):
                para.append(lines[i].strip())
                i += 1
            out.append(f"<p>{_inline(' '.join(para))}</p>")
    return _restore("\n".join(out), store)


# ---------------------------------------------------------------- Lean helpers

def _strip_lean_comments(text):
    """Strip Lean `/- ... -/` block comments (nested) and `-- ...` line comments, preserving line count."""
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth == 0 and text[i:i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i:i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            ch = text[i]
            out.append(ch if depth == 0 or ch == "\n" else " ")
            i += 1
    return "".join(out)


def _find_top_level_assign(line):
    """Return index of a declaration-level `:=` in `line`, ignoring `let`/`letI`/`have` bindings."""
    stripped = line.lstrip()
    if re.match(r"^(?:let|letI|have|haveI)\b", stripped):
        return -1
    # Ignore `:=` that follows a `let ` on the same line (e.g. `∃ ..., let x := ...`)
    m_let = re.search(r"\b(?:let|letI)\b", line)
    pos = line.find(" :=")
    if pos == -1:
        return -1
    if m_let and m_let.start() < pos:
        return -1
    return pos


def extract_lean_declaration(rel_path, decl_name):
    """Find `decl_name` in `rel_path` and return `(line_no, signature_snippet)`."""
    p = ROOT / rel_path
    if not p.is_file():
        fail(f"solved_catalog: Lean file {rel_path!r} does not exist")
    lines = p.read_text(encoding="utf-8").splitlines()
    pat = re.compile(
        rf"^(?:@\[[^\]]+\]\s+)?(?:protected\s+)?(?:noncomputable\s+)?(?:theorem|lemma|def)\s+{re.escape(decl_name)}\b"
    )
    for idx, line in enumerate(lines):
        if pat.match(line):
            sig_lines = []
            for j in range(idx, min(idx + 24, len(lines))):
                cur = lines[j]
                if j > idx and re.match(r"^\s*\|", cur):
                    # Pattern-matching equation compiler arms (`| 0 => ...`) start the proof/body
                    sig_lines.append("  | …")
                    break
                if " := by" in cur:
                    sig_lines.append(cur.split(" := by", 1)[0] + " := by …")
                    break
                if cur.rstrip().endswith(":= by"):
                    sig_lines.append(cur + " …")
                    break
                assign_pos = _find_top_level_assign(cur)
                if assign_pos != -1:
                    sig_lines.append(cur[:assign_pos] + " := …")
                    break
                sig_lines.append(cur)
                if cur.strip().endswith("where"):
                    break
            return idx + 1, "\n".join(sig_lines)
    fail(f"solved_catalog: declaration {decl_name!r} not found in {rel_path!r}")


_THEOREM_LINE_RE = re.compile(
    r"^(?:@\[[^\]]+\]\s+)?(?:private\s+|protected\s+)?(?:theorem|lemma)\s+[A-Za-z0-9_']+\b"
)
_PUBLIC_THEOREM_LINE_RE = re.compile(
    r"^(?:@\[[^\]]+\]\s+)?(?:protected\s+)?(?:theorem|lemma)\s+[A-Za-z0-9_']+\b"
)


def count_proved_lean_theorems():
    """Count source-level `theorem`/`lemma` declarations across Known/ and Bridge/
    (stripping comments and excluding 0-theorem import barrels)."""
    total = 0
    proof_files = 0
    for base in (ROOT / "lean" / "InfoTheory" / "Bridge", ROOT / "lean" / "InfoTheory" / "Known"):
        if base.is_dir():
            for f in sorted(base.rglob("*.lean")):
                cleaned = _strip_lean_comments(f.read_text(encoding="utf-8"))
                n_in_file = sum(1 for line in cleaned.splitlines() if _THEOREM_LINE_RE.match(line))
                if n_in_file > 0:
                    proof_files += 1
                    total += n_in_file
    return total, proof_files


def load_certificate_info(short_mod):
    cert_path = LEAN_CERTS_DIR / f"{short_mod}.lean"
    if not cert_path.is_file():
        return None
    text = cert_path.read_text(encoding="utf-8")
    cleaned_lines = _strip_lean_comments(text).splitlines()
    rel_path = f"lean/InfoTheory/Known/Certificates/{short_mod}.lean"
    doc_match = re.search(r"/-!(.*?)-/", text, flags=re.S)
    doc = doc_match.group(1).strip() if doc_match else ""
    decls = []
    for idx, line in enumerate(cleaned_lines, 1):
        if _PUBLIC_THEOREM_LINE_RE.match(line):
            m = re.search(r"\b(?:theorem|lemma)\s+([A-Za-z0-9_']+)\b", line)
            if m:
                decls.append((m.group(1), idx))
    decl_names = {name for name, _ in decls}
    settled_kind = None
    if "statement_false" in decl_names:
        settled_kind = "false"
    elif "statement_true" in decl_names:
        settled_kind = "true"
    return {
        "file": rel_path,
        "module": f"InfoTheory.Known.Certificates.{short_mod}",
        "doc": doc,
        "decls": decls,
        "settled_kind": settled_kind,
        "code": text.strip(),
    }


# ---------------------------------------------------------------- last-updated dates

DATE_IGNORE_FILE = ROOT / ".site-date-ignore-revs"


def _date_ignore_revs():
    """Commits that should not count as an 'update' (bulk cosmetic edits), one SHA per line."""
    if not DATE_IGNORE_FILE.is_file():
        return set()
    revs = set()
    for line in DATE_IGNORE_FILE.read_text(encoding="utf-8").splitlines():
        line = line.split("#", 1)[0].strip()
        if line:
            revs.add(line)
    return revs


def git_last_dates():
    """Map repo-relative path -> ISO timestamp of the last commit touching it (newest first).

    Needs full history (CI checks out with fetch-depth: 0). Returns {} if git is unavailable,
    in which case pages simply omit dates and sort by title.
    """
    ignore = _date_ignore_revs()
    try:
        out = subprocess.check_output(
            ["git", "log", "--format=%x01%H %cI", "--name-only", "--no-renames", "HEAD"],
            cwd=ROOT, stderr=subprocess.DEVNULL,
        ).decode("utf-8", "replace")
    except Exception:
        return {}
    dates, cur, skip = {}, None, False
    for line in out.splitlines():
        if line.startswith("\x01"):
            sha, _, cur = line[1:].partition(" ")
            skip = any(sha.startswith(r) for r in ignore)
        elif line and cur and not skip and line not in dates:
            dates[line] = cur
    return dates


def last_updated(dates, paths=(), prefixes=()):
    best = ""
    for p in paths:
        best = max(best, dates.get(p, ""))
    if prefixes:
        for p, d in dates.items():
            if d > best and p.startswith(prefixes):
                best = d
    return best


def fmt_date(iso):
    if not iso:
        return ""
    d = datetime.date.fromisoformat(iso[:10])
    return f"{d:%b} {d.day}, {d.year}"


# ---------------------------------------------------------------- papers

PAPER_DIR = ROOT / "paper"

# Primary catalog problem(s) each manuscript is about. Papers not listed here fall back to the
# problems whose Markdown mentions `paper/<slug>`.
PAPER_PROBLEMS = {
    "bs-zic-capacity": ["binary-symmetric-z-interference-channel"],
    "cantor-mmse-midpoint-disproof": ["mmse-dimension-single-crossing"],
    "cascade-rate-distortion": ["cascade-rate-distortion-side-info"],
    "catalog-methodology": [],
    "exact-common-information-nonattainment": ["common-information-exact-vs-wyner"],
    "hll-independent-verification": ["marton-inner-bound-tightness"],
    "mrs-gerber-cyclic-groups-disproof": ["mrs-gerber-general"],
    "mutual-information-sharp-continuity": ["conditional-entropy-sharp-continuity"],
    "n4-courtade-kumar": ["courtade-kumar"],
    "qsc-two-valued-hypercontractivity": ["hypercontractivity-ribbon-discrete"],
    "sdpi-hypercontractivity-separation": ["sdpi-kl-vs-chisq-equality"],
    "witsenhausen-forest-subadditivity": ["graph-entropy-subadditivity"],
    "wyner-ziv-second-order-dispersion": ["non-asymptotic-lossy-dispersion"],
}

_TEX_ACCENTS = {
    ("'", "a"): "á", ("'", "e"): "é", ("'", "i"): "í", ("'", "o"): "ó", ("'", "u"): "ú",
    ("`", "a"): "à", ("`", "e"): "è", ('"', "a"): "ä", ('"', "o"): "ö", ('"', "u"): "ü",
    ("^", "e"): "ê", ("~", "n"): "ñ", ("c", "c"): "ç", ("v", "s"): "š", ("v", "c"): "č",
}


def _braced(text, i):
    """Return (content, end) for the balanced {...} group starting at text[i] == '{'."""
    depth = 0
    for j in range(i, len(text)):
        if text[j] == "{" and text[j - 1] != "\\":
            depth += 1
        elif text[j] == "}" and text[j - 1] != "\\":
            depth -= 1
            if depth == 0:
                return text[i + 1:j], j + 1
    return None, len(text)


def _tex_macros(tex):
    """Zero-argument \\newcommand / \\DeclareMathOperator definitions, for inlining into abstracts."""
    macros = {}
    for m in re.finditer(r"\\(newcommand|renewcommand|DeclareMathOperator)\*?\{?\\([A-Za-z]+)\}?\s*(\[\d\])?\s*(?=\{)", tex):
        if m.group(3):  # macros with arguments are not inlined
            continue
        body, _ = _braced(tex, m.end())
        if body is None:
            continue
        macros[m.group(2)] = r"\operatorname{" + body + "}" if m.group(1) == "DeclareMathOperator" else body
    return macros


def tex_to_html(text, macros=None):
    """Best-effort LaTeX prose -> HTML; math is left in $...$ for MathJax."""
    text = re.sub(r"(?<!\\)%.*", "", text)
    text = html.escape(text, quote=False)
    for name, body in sorted((macros or {}).items(), key=lambda kv: -len(kv[0])):
        text = re.sub(r"\\" + name + r"(?![A-Za-z])", lambda _m, b=body: b, text)
    for (acc, ch), rep in _TEX_ACCENTS.items():
        a = re.escape(acc)
        text = re.sub(r"\\" + a + r"\{?" + ch + r"\}?", rep, text)
        text = re.sub(r"\\" + a + r"\{?" + ch.upper() + r"\}?", rep.upper(), text)
    text = re.sub(r"\\(?:cite|citep|citet|ref|eqref|cref|Cref|autoref|label)(?:\[[^\]]*\])?\{[^}]*\}", "", text)
    text = re.sub(r"\\(?:emph|textit)\{([^{}]*)\}", r"<em>\1</em>", text)
    text = re.sub(r"\\textbf\{([^{}]*)\}", r"<strong>\1</strong>", text)
    text = re.sub(r"\\(?:texttt|url)\{([^{}]*)\}", r"<code>\1</code>", text)
    text = re.sub(r"\\(?:textsc|textrm|mbox|text)\{([^{}]*)\}", r"\1", text)
    # outside math only
    parts = re.split(r"(\$\$.*?\$\$|\$[^$]*\$)", text, flags=re.S)
    for k in range(0, len(parts), 2):
        t = parts[k]
        t = t.replace("\\\\", " ").replace("---", "—").replace("--", "–")
        t = t.replace("``", "“").replace("''", "”").replace("~", " ")
        t = re.sub(r"\\([.,;: ])", lambda m: " " if m.group(1) == " " else m.group(1), t)
        t = re.sub(r"\\(?:[A-Za-z]+)\b\s*", "", t)  # drop leftover prose commands
        t = t.replace("{", "").replace("}", "")
        parts[k] = t
    text = "".join(parts)
    return re.sub(r"\s+", " ", text).strip()


def load_papers(problems_by_id, dates):
    papers = []
    if not PAPER_DIR.is_dir():
        return papers
    for d in sorted(p for p in PAPER_DIR.iterdir() if p.is_dir()):
        tex_path, pdf_path = d / "main.tex", d / "main.pdf"
        if not tex_path.is_file():
            continue
        tex = tex_path.read_text(encoding="utf-8")
        macros = _tex_macros(tex)
        m = re.search(r"\\title\{((?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*)\}", tex, flags=re.S)
        title = tex_to_html(m.group(1), macros) if m else d.name
        m = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", tex, flags=re.S)
        abstract = tex_to_html(m.group(1), macros) if m else ""
        kw_m = re.search(r"\\begin\{IEEEkeywords\}(.*?)\\end\{IEEEkeywords\}", tex, flags=re.S)
        keywords = tex_to_html(kw_m.group(1), macros) if kw_m else ""
        summary = ""
        readme = d / "README.md"
        if readme.is_file():
            rm = re.search(r"\*\*Plain-language summary:\*\*\s*(.+?)(?:\n\s*\n|\Z)",
                           readme.read_text(encoding="utf-8"), flags=re.S)
            if rm:
                summary = " ".join(rm.group(1).split())
        slug = d.name
        if slug in PAPER_PROBLEMS:
            related = PAPER_PROBLEMS[slug]
        else:
            related = sorted(
                pid for pid in problems_by_id
                if f"paper/{slug}" in (ROOT / "problems" / f"{pid}.md").read_text(encoding="utf-8")
            )
        for pid in related:
            if pid not in problems_by_id:
                fail(f"PAPER_PROBLEMS[{slug!r}] references unknown problem {pid!r}")

        review_path = d / "REVIEW.md"
        review_meta, review_body = {}, ""
        if review_path.is_file():
            rtext = review_path.read_text(encoding="utf-8")
            if rtext.startswith("---"):
                review_meta, review_body = parse_frontmatter(review_path)
            else:
                review_body = rtext.strip()

        ed_status = review_meta.get("editorial_status", "unreviewed")
        if ed_status not in PAPER_STATUS_META:
            fail(f"{review_path}: unknown editorial_status {ed_status!r}; expected one of {sorted(PAPER_STATUS_META)}")
        default_cat = (
            problems_by_id[related[0]][0].get("category", "methodology")
            if related else "methodology"
        )
        cat = review_meta.get("category", default_cat)
        if cat not in PAPER_CATEGORY_LABELS:
            fail(f"{review_path}: unknown paper category {cat!r}; expected one of {sorted(PAPER_CATEGORY_LABELS)}")
        tags = review_meta.get("tags", [])
        if isinstance(tags, str):
            tags = [t.strip() for t in tags.split(",") if t.strip()]

        rel = f"paper/{slug}/"
        papers.append({
            "slug": slug,
            "title": title,
            "title_plain": html.unescape(re.sub(r"<[^>]+>", "", title)),
            "abstract": abstract,
            "keywords": keywords,
            "summary": summary,
            "has_pdf": pdf_path.is_file(),
            "pdf_path": pdf_path,
            "has_review": review_path.is_file(),
            "review_meta": review_meta,
            "review_body": review_body,
            "editorial_status": ed_status,
            "status_rank": PAPER_STATUS_META[ed_status][1],
            "target_venue": review_meta.get("target_venue", ""),
            "category": cat,
            "review_rounds": review_meta.get("review_rounds", ""),
            "last_reviewed": review_meta.get("last_reviewed", ""),
            "verdict_summary": review_meta.get("verdict_summary", ""),
            "next_steps": review_meta.get("next_steps", ""),
            "tags": tags,
            "has_readme": readme.is_file(),
            "related": related,
            "updated": last_updated(dates, prefixes=(rel,)),
            "draft": "Author list" in tex or "DRAFT" in tex,
        })
    papers.sort(key=lambda p: (
        p["status_rank"],
        -int(p["updated"][:10].replace("-", "")) if p["updated"] else 0,
        p["slug"],
    ))
    return papers


# ---------------------------------------------------------------- templates

MATHJAX = (
    '<script>MathJax={tex:{inlineMath:[["$","$"],["\\\\(","\\\\)"]]}};</script>'
    '<script defer src="https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-chtml.js"></script>'
)

REPO_URL = "https://github.com/gokhanmergen/information-theory-problems"

NAV_ITEMS = [
    ("open", "index.html", "Open problems"),
    ("solved", "solved/index.html", "Solved theorems"),
    ("papers", "papers/index.html", "Papers"),
    ("about", "about.html", "Guide"),
]


def make_filter_js(noun="problems", default_sort="updated"):
    """Client-side search / filter / sort for a page of `.card[data-cat]` elements inside #card-list."""
    return f"""<script>
(function(){{
  const list = document.getElementById('card-list');
  if (!list) return;
  const cards = Array.from(list.querySelectorAll('.card[data-cat]'));
  const q = document.getElementById('search');
  const catSel = document.getElementById('filter-cat');
  const sortSel = document.getElementById('sort');
  const certBox = document.getElementById('filter-cert');
  const countEl = document.getElementById('match-count');
  const empty = document.getElementById('no-results');
  let activeStatus = 'all';

  const cmp = {{
    readiness: (a, b) => (Number.isFinite(+a.dataset.rank) ? +a.dataset.rank : 9) - (Number.isFinite(+b.dataset.rank) ? +b.dataset.rank : 9) || (b.dataset.updated || '').localeCompare(a.dataset.updated || '') || a.dataset.title.localeCompare(b.dataset.title),
    updated: (a, b) => (b.dataset.updated || '').localeCompare(a.dataset.updated || '') || a.dataset.title.localeCompare(b.dataset.title),
    title: (a, b) => a.dataset.title.localeCompare(b.dataset.title),
    oldest: (a, b) => (parseInt(a.dataset.year) || 9999) - (parseInt(b.dataset.year) || 9999) || a.dataset.title.localeCompare(b.dataset.title),
    newest: (a, b) => (parseInt(b.dataset.year) || 0) - (parseInt(a.dataset.year) || 0) || a.dataset.title.localeCompare(b.dataset.title),
    attempts: (a, b) => (parseInt(b.dataset.attempts) || 0) - (parseInt(a.dataset.attempts) || 0) || a.dataset.title.localeCompare(b.dataset.title),
    catalog: (a, b) => (parseInt(a.dataset.order) || 0) - (parseInt(b.dataset.order) || 0),
  }};

  function apply(){{
    const term = (q && q.value ? q.value : '').trim().toLowerCase();
    const cat = catSel ? catSel.value : 'all';
    const certOnly = certBox ? certBox.checked : false;
    const sortKey = sortSel ? sortSel.value : '{default_sort}';
    cards.sort(cmp[sortKey] || cmp.title).forEach(c => list.appendChild(c));
    let shown = 0;
    for (const c of cards){{
      const ok = (cat === 'all' || c.dataset.cat === cat)
        && (activeStatus === 'all' || c.dataset.status === activeStatus)
        && (!certOnly || c.dataset.cert === 'yes')
        && (!term || (c.dataset.search || '').includes(term));
      c.hidden = !ok;
      if (ok) shown++;
    }}
    if (countEl) countEl.textContent = shown === cards.length
      ? 'Showing all ' + cards.length + ' {noun}'
      : 'Showing ' + shown + ' of ' + cards.length + ' {noun}';
    if (empty) empty.hidden = shown !== 0;
  }}

  document.querySelectorAll('[data-filter-status]').forEach(btn => {{
    btn.addEventListener('click', () => {{
      document.querySelectorAll('[data-filter-status]').forEach(b => {{
        b.classList.remove('active'); b.setAttribute('aria-pressed', 'false');
      }});
      btn.classList.add('active'); btn.setAttribute('aria-pressed', 'true');
      activeStatus = btn.dataset.filterStatus;
      apply();
    }});
  }});
  const reset = document.getElementById('reset-filters');
  if (reset) reset.addEventListener('click', () => {{
    if (q) q.value = '';
    if (catSel) catSel.value = 'all';
    if (certBox) certBox.checked = false;
    const allBtn = document.querySelector('[data-filter-status="all"]');
    if (allBtn) allBtn.click(); else apply();
  }});
  [q, catSel, sortSel, certBox].forEach(el => {{
    if (el) el.addEventListener(el === q ? 'input' : 'change', apply);
  }});
  apply();
}})();
</script>"""


def page(title, body_html, depth=0, active="open", extra_js="", description=""):
    rel = "../" * depth
    nav = "".join(
        f'<a href="{rel}{href}"{" class=\"nav-active\" aria-current=\"page\"" if key == active else ""}>{label}</a>'
        for key, href, label in NAV_ITEMS
    )
    desc = description or (
        "A newcomer-friendly catalog of open problems in information theory, with precise "
        "Lean 4 statements, machine-checked known results, attempts and papers."
    )
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(title)}</title>
<meta name="description" content="{html.escape(desc)}">
<link rel="stylesheet" href="{rel}style.css">
{MATHJAX}
</head>
<body>
<a class="skip-link" href="#main">Skip to content</a>
<header class="site-header">
  <div class="header-inner">
    <a class="brand" href="{rel}index.html"><span class="brand-mark" aria-hidden="true">H(X)</span><span>Information Theory Problems</span></a>
    <nav class="header-nav" aria-label="Main">{nav}</nav>
  </div>
</header>
<main id="main">
{body_html}
</main>
<footer>
  <p>An open, community-maintained catalog. Problems, corrections, Lean proofs and attempts (by people or AI agents) are welcome on
  <a href="{REPO_URL}">GitHub</a>. New here? Start with the <a href="{rel}about.html">guide</a>.</p>
</footer>
{extra_js}
</body>
</html>
"""


def badge(status):
    label = STATUS_LABELS.get(status, status)
    tip = STATUS_DESCRIPTIONS.get(status, "")
    return (f'<span class="badge badge-{html.escape(status)}" title="{html.escape(tip)}">'
            f'{html.escape(label)}</span>')


def formal_status_badge(formal_status):
    if not formal_status:
        return ""
    if formal_status not in FORMAL_STATUS_META:
        fail(f"unknown formal_status {formal_status!r}; expected one of {sorted(FORMAL_STATUS_META)}")
    label, desc = FORMAL_STATUS_META[formal_status]
    return (f'<span class="badge badge-formal-{html.escape(formal_status)}" title="{html.escape(desc)}">'
            f'{html.escape(label)}</span>')


def plural(n, word, plural_word=None):
    return f"{n} {word if n == 1 else (plural_word or word + 's')}"


def load_attempts(problem_id):
    adir = ROOT / "attempts" / problem_id
    if not adir.is_dir():
        return []
    attempts = []
    for f in sorted(adir.glob("*.md")):
        meta, body = parse_frontmatter(f)
        if meta.get("problem") != problem_id:
            fail(f"{f}: frontmatter problem={meta.get('problem')!r} != dir {problem_id!r}")
        attempts.append((f.name, meta, body))
    return attempts


def load_lean_info(meta):
    lean_file = meta.get("lean_file", "")
    lean_module = meta.get("lean_module", "")
    if not lean_file:
        return None
    p = ROOT / lean_file
    if not p.is_file():
        fail(f"{meta['id']}: lean_file {lean_file!r} does not exist")
    short_mod = lean_module.split(".")[-1] if lean_module else p.stem
    sol_file = LEAN_SOLUTIONS_DIR / f"{short_mod}.lean"
    return {
        "file": lean_file,
        "module": lean_module,
        "short_mod": short_mod,
        "code": p.read_text(encoding="utf-8").strip(),
        "has_solution": sol_file.is_file(),
        "solution_file": f"lean/InfoTheory/Solutions/{short_mod}.lean",
        "cert": load_certificate_info(short_mod),
    }


ATTEMPT_TYPE_HELP = {
    "full-solution-claim": "claims to solve the whole problem",
    "partial-result": "a new result short of a full solution",
    "new-bound": "improves a known bound",
    "reduction": "relates the problem to another one",
    "numerical-evidence": "computations for or against a conjecture",
    "survey": "summarizes what is known",
    "dead-end": "a documented approach that fails, and why",
}


def toc_html(items):
    if len(items) < 3:
        return ""
    links = "".join(f'<li><a href="#{hid}">{label}</a></li>' for hid, label in items)
    return f'<nav class="toc" aria-label="On this page"><span class="toc-label">On this page</span><ul>{links}</ul></nav>'


def stat(num, label, hint=""):
    t = f' title="{html.escape(hint)}"' if hint else ""
    return f'<div class="stat"{t}><span class="stat-num">{num}</span><span class="stat-lbl">{label}</span></div>'


# ---------------------------------------------------------------- pages

def build_about(n_total, n_open, n_lean, n_certified, n_classical, n_papers):
    status_rows = "".join(
        f"<tr><td>{badge(k)}</td><td>{html.escape(STATUS_DESCRIPTIONS[k])}</td></tr>" for k in STATUS_LABELS
    )
    formal_rows = "".join(
        f"<tr><td>{formal_status_badge(k)}</td><td>{html.escape(desc)}</td></tr>"
        for k, (_, desc) in FORMAL_STATUS_META.items()
    )
    attempt_rows = "".join(
        f"<tr><td><span class=\"tag\">{html.escape(k)}</span></td><td>{html.escape(v[0].upper() + v[1:])}.</td></tr>"
        for k, v in ATTEMPT_TYPE_HELP.items()
    )
    paper_rows = "".join(
        f"<tr><td>{paper_status_badge(k)}</td><td>{html.escape(desc)}</td></tr>"
        for k, (_, _, desc) in PAPER_STATUS_META.items()
        if k != "unreviewed"
    )
    body = f"""
<p class="breadcrumb"><a href="index.html">← All open problems</a></p>
<h1>A guide for newcomers</h1>
<p class="lede">This site collects well-known unsolved questions in information theory and states each one precisely
enough that a computer can check a proposed answer. You don't need to know Lean or be an expert to browse it.</p>

{toc_html([("what", "What is this?"), ("read", "Reading a problem page"), ("badges", "What the labels mean"),
           ("lean", "Lean, explained"), ("glossary", "Glossary"), ("contribute", "How to contribute")])}

<h2 id="what">What is this?</h2>
<p><strong>Information theory</strong> is the mathematics of communication, compression and secrecy. It asks
questions like: how fast can data be sent reliably over a noisy link? How small can a file be compressed?
How much can an eavesdropper learn? Claude Shannon answered the simplest versions of these questions in 1948.
Many natural follow-up questions are still unsolved decades later, and this site lists {n_total} of them
({n_open} still open or only partly solved).</p>
<p>The site has four parts:</p>
<ul>
<li><a href="index.html"><strong>Open problems</strong></a>: the catalog. Each problem has a plain-language summary, background,
what is known so far, and a precise statement.</li>
<li><a href="solved/index.html"><strong>Solved theorems</strong></a>: {n_classical} classical textbook results (Shannon's theorems and
their relatives) whose proofs have been checked by computer. They are the building blocks for the open problems.</li>
<li><a href="papers/index.html"><strong>Papers</strong></a>: {n_papers} manuscripts written in this project about particular problems.</li>
<li>This <strong>guide</strong>.</li>
</ul>

<h2 id="read">Reading a problem page</h2>
<ol>
<li><strong>Summary and statement.</strong> The top of the page says what is being asked, in plain words and then precisely.</li>
<li><strong>Background and what is known.</strong> Why the problem matters, the best results so far, and references.</li>
<li><strong>Papers and related theorems.</strong> Manuscripts from this project and computer-checked classical results that the problem builds on.</li>
<li><strong>Lean formalization.</strong> The exact statement in the Lean 4 proof language ({n_lean} problems have one). It is collapsed by
default; you only need it if you want to check or submit a formal proof.</li>
<li><strong>Attempts.</strong> Write-ups by people or AI agents that tried the problem, including failed approaches.
Every claim in an attempt is labeled <em>proved</em>, <em>sketch</em>, <em>heuristic</em> or <em>conjectural</em>, so you can tell
a finished proof from an educated guess.</li>
</ol>
<p>On the problem list, <em>Sort by → Recently updated</em> (the default) shows the problems with the latest activity first.</p>

<h2 id="badges">What the labels mean</h2>
<p>Every problem has one <strong>status</strong>:</p>
<div class="tablewrap"><table class="legend">{status_rows}</table></div>
<p>Some problems also carry a <strong>formalization label</strong>. These are about the Lean version of the problem, which can differ
from the informal question (see the next section):</p>
<div class="tablewrap"><table class="legend">{formal_rows}</table></div>
<p><span class="badge badge-certified">certified bounds</span> means the known partial results quoted for a problem
(for example "the answer is between A and B") have themselves been proved in Lean, about exactly the objects in its formal
statement. {n_certified} of {n_total} problems have this. It is evidence that the formal statement is meaningful, not a solution.</p>
<p>Attempts are labeled by type:</p>
<div class="tablewrap"><table class="legend">{attempt_rows}</table></div>
<p>Manuscripts on the <a href="papers/index.html">Papers</a> page carry an <strong>editorial status</strong> reflecting their repeated peer-review verdict:</p>
<div class="tablewrap"><table class="legend">{paper_rows}</table></div>

<h2 id="lean">Lean, explained</h2>
<p><a href="https://lean-lang.org/">Lean 4</a> is a programming language for writing mathematical statements and proofs that a
computer checks line by line. For each problem the catalog fixes ("freezes") a Lean statement called <code>Statement</code>.
Anyone who writes a Lean proof of <code>Statement</code>, or of its negation <code>¬ Statement</code>, can have it checked automatically:
no referee has to trust the argument.</p>
<p>Two caveats. First, a Lean statement is only as good as its translation of the informal problem, and translations can be wrong.
When that happens the problem gets a label such as <em>Lean statement false</em>, and the statement is repaired. Second, a
checked proof is only trusted if it uses Lean's three standard axioms and no <code>sorry</code> (Lean's placeholder for a missing proof).
The repository's scripts check both.</p>

<h2 id="glossary">Glossary</h2>
<dl class="glossary">
<dt>Capacity</dt><dd>The highest rate (bits per channel use) at which information can be sent with vanishing error probability.</dd>
<dt>Channel</dt><dd>A model of a noisy link: for each input it gives a probability distribution over outputs.</dd>
<dt>Entropy</dt><dd>The average uncertainty of a random variable, in bits. It is the limit of lossless compression.</dd>
<dt>Mutual information</dt><dd>How much observing one random variable tells you about another.</dd>
<dt>Rate region</dt><dd>For networks with several users, the set of all combinations of rates that can be achieved at once.</dd>
<dt>Single-letter characterization</dt><dd>A formula for a capacity or rate that involves only one use of the channel or source,
rather than a limit over ever-longer blocks. Many open problems ask for one.</dd>
<dt>Achievability / converse</dt><dd>An achievability result shows some rate can be reached; a converse shows no scheme can do better.
A problem is solved when the two meet.</dd>
<dt>Frozen statement</dt><dd>The fixed Lean version of a problem that proofs are checked against. Only a separate, reviewed fix may change it.</dd>
<dt>Certificate</dt><dd>A Lean file proving the known bounds quoted for a problem, about the exact objects in its frozen statement.</dd>
<dt><code>sorry</code></dt><dd>Lean's placeholder for an unfinished proof. Results on this site are checked to contain none.</dd>
</dl>

<h2 id="contribute">How to contribute</h2>
<p>Everything lives in the <a href="{REPO_URL}">GitHub repository</a>. You can:</p>
<ul>
<li>propose a new problem or fix an error in a problem's description;</li>
<li>add an <strong>attempt</strong> (a partial result, a survey, numerical evidence, or a documented dead end) following the
<a href="{REPO_URL}/blob/main/AGENTS.md">attempt protocol</a>;</li>
<li>submit a Lean proof or disproof of a frozen statement and verify it with
<code>python3 scripts/verify_proof.py --verify &lt;problem-id&gt;</code>.</li>
</ul>
<p>Honest partial progress is welcome. A clearly labeled heuristic or a well-documented failed approach is as useful as a new theorem.</p>
"""
    (SITE / "about.html").write_text(
        page("Guide · Information Theory Problems", body, depth=0, active="about",
             description="A newcomer's guide to the open problems in information theory catalog: labels, Lean 4, and how to contribute."),
        encoding="utf-8",
    )


def paper_status_badge(ed_status):
    label, _, desc = PAPER_STATUS_META.get(ed_status, PAPER_STATUS_META["unreviewed"])
    return (f'<span class="badge badge-paper-{html.escape(ed_status)}" title="{html.escape(desc)}">'
            f'{html.escape(label)}</span>')


def build_papers(papers, problems_by_id):
    (SITE / "papers").mkdir(parents=True, exist_ok=True)
    status_counts = {k: 0 for k in PAPER_STATUS_META}
    cat_counts = {}
    cards = []
    for pp in papers:
        ed_status = pp["editorial_status"]
        status_counts[ed_status] = status_counts.get(ed_status, 0) + 1
        cat = pp["category"]
        cat_label = PAPER_CATEGORY_LABELS.get(cat, cat)
        cat_counts[cat] = cat_counts.get(cat, 0) + 1

        if pp["has_pdf"]:
            shutil.copy(pp["pdf_path"], SITE / "papers" / f'{pp["slug"]}.pdf')

        src = f'{REPO_URL}/tree/{GITHUB_REF}/paper/{pp["slug"]}'
        review_href = f'{html.escape(pp["slug"])}-review.html'
        links = []
        if pp["has_pdf"]:
            links.append(f'<a class="btn btn-primary" href="{html.escape(pp["slug"])}.pdf">Read PDF</a>')
        if pp["has_review"]:
            links.append(f'<a class="btn" href="{review_href}">Peer review &amp; next steps</a>')
        links.append(f'<a class="btn" href="{src}">LaTeX source</a>')

        rel = "".join(
            f'<a class="chip" href="../problems/{html.escape(pid)}.html">{html.escape(problems_by_id[pid][0]["title"])}</a>'
            for pid in pp["related"]
        )
        rel_html = f'<div class="paper-related"><span class="muted">About:</span> {rel}</div>' if rel else (
            '<div class="paper-related"><span class="muted">About:</span> formalization methodology &amp; catalog</div>'
        )

        meta_bits = [html.escape(cat_label)]
        if pp["target_venue"]:
            meta_bits.append(html.escape(pp["target_venue"]))
        if pp["review_rounds"]:
            meta_bits.append(plural(int(pp["review_rounds"]), "review round") if str(pp["review_rounds"]).isdigit() else f'Review: {html.escape(str(pp["review_rounds"]))}')
        if pp["updated"]:
            meta_bits.append(f'Updated {fmt_date(pp["updated"])}')

        verdict_html = ""
        if pp["verdict_summary"] or pp["next_steps"]:
            vbits = []
            if pp["verdict_summary"]:
                vbits.append(f'<div><strong>Review verdict:</strong> {html.escape(pp["verdict_summary"])}</div>')
            if pp["next_steps"]:
                vbits.append(f'<div><strong>Next steps:</strong> {html.escape(pp["next_steps"])}</div>')
            verdict_html = f'<div class="paper-verdict paper-verdict-{html.escape(ed_status)}">{"".join(vbits)}</div>'

        summary = f'<p class="paper-summary">{html.escape(pp["summary"])}</p>' if pp["summary"] else ""
        abstract = (
            f'<details class="abstract"><summary>Abstract</summary><p>{pp["abstract"]}</p></details>'
            if pp["abstract"] else ""
        )
        related_titles = " ".join(problems_by_id[pid][0]["title"] for pid in pp["related"])
        search_blob = " ".join([
            pp["slug"], pp["title_plain"], pp["summary"],
            html.unescape(re.sub(r"<[^>]+>", "", pp["abstract"])),
            html.unescape(re.sub(r"<[^>]+>", "", pp["keywords"])),
            cat, cat_label, ed_status, PAPER_STATUS_META[ed_status][0],
            pp["target_venue"], pp["verdict_summary"], pp["next_steps"],
            " ".join(pp["tags"]), " ".join(pp["related"]), related_titles,
        ]).lower()

        cards.append(
            f'<article class="card paper-card" id="{html.escape(pp["slug"])}" '
            f'data-cat="{html.escape(cat)}" data-status="{html.escape(ed_status)}" '
            f'data-rank="{pp["status_rank"]}" data-updated="{html.escape(pp["updated"])}" '
            f'data-title="{html.escape(pp["title_plain"].lower())}" data-search="{html.escape(search_blob)}">'
            f'<div class="card-top"><h2>{pp["title"]}</h2>'
            f'<div class="badges">{paper_status_badge(ed_status)}</div></div>'
            f'<div class="card-meta">{" · ".join(meta_bits)}</div>'
            f'{rel_html}{summary}{verdict_html}{abstract}'
            f'<div class="paper-links">{"".join(links)}</div>'
            f'</article>'
        )

        # Render individual on-site Peer Review & Next Steps page
        if pp["has_review"]:
            r_parts = [
                '<p class="breadcrumb"><a href="index.html">← All papers</a></p>',
                f'<div class="page-head"><h1>Peer Review: {pp["title"]}</h1>'
                f'<div class="badges">{paper_status_badge(ed_status)}</div></div>',
                f'<p class="provenance">{" · ".join(meta_bits)}</p>',
                verdict_html,
                '<div class="paper-links" style="margin-bottom:1.2rem">'
                + (f'<a class="btn btn-primary" href="{html.escape(pp["slug"])}.pdf">Read PDF</a>' if pp["has_pdf"] else "")
                + f'<a class="btn" href="{src}">LaTeX source</a>'
                + f'<a class="btn" href="{GITHUB_BLOB}/paper/{html.escape(pp["slug"])}/REVIEW.md">Raw REVIEW.md</a>'
                + '</div>',
                f'<article class="prose">{md_to_html(pp["review_body"])}</article>',
            ]
            (SITE / "papers" / f'{pp["slug"]}-review.html').write_text(
                page(
                    f'Review · {pp["title_plain"]} · Papers',
                    "\n".join(r_parts),
                    depth=1,
                    active="papers",
                    description=pp["verdict_summary"] or f'Peer review and next steps for {pp["title_plain"]}.',
                ),
                encoding="utf-8",
            )

    n_papers = len(papers)
    cat_options = [f'<option value="all">All topics ({n_papers})</option>'] + [
        f'<option value="{html.escape(k)}">{html.escape(v)} ({cat_counts[k]})</option>'
        for k, v in PAPER_CATEGORY_LABELS.items() if k in cat_counts
    ]
    pill_specs = [
        ("all", f"All ({n_papers})"),
        ("t-it-ready", f'T-IT Ready ({status_counts["t-it-ready"]})'),
        ("major-update", f'Major Update ({status_counts["major-update"]})'),
        ("technical-note", f'Note / Other Venue ({status_counts["technical-note"]})'),
        ("archive-or-delete", f'Archive / Delete ({status_counts["archive-or-delete"]})'),
    ]
    status_pills = "".join(
        f'<button class="pill{" active" if k == "all" else ""}" aria-pressed="{"true" if k == "all" else "false"}" '
        f'data-filter-status="{k}">{label}</button>'
        for k, label in pill_specs
        if k == "all" or status_counts.get(k, 0) > 0
    )

    intro = (
        '<section class="hero">'
        '<h1>Papers</h1>'
        f'<p class="lede">{plural(n_papers, "standalone manuscript")} written around open problems in information theory '
        '(plus expository, verification, and formalization-methodology notes). Every manuscript is audited against '
        '<em>IEEE Transactions on Information Theory</em> standards across repeated independent review passes; '
        'see the <a href="' + f'{REPO_URL}/blob/main/paper/MANUSCRIPT_STANDARDS.md' + '">manuscript standards</a>.</p>'
        '<div class="callout callout-warn"><strong>Pre-submission status.</strong> These manuscripts have undergone '
        'repeated multi-agent peer review and verification, not external journal peer review. Editorial badges honestly '
        'separate <em>T-IT ready</em> drafts (pending final human author sign-off) from papers requiring a '
        '<em>major update</em>, <em>notes / other venues</em>, and drafts marked <em>archive / delete</em> due to '
        'fatal scope, novelty, or superseding issues.</div>'
        '</section>'
        '<div class="stats">'
        + stat(status_counts["t-it-ready"], "T-IT ready drafts", PAPER_STATUS_META["t-it-ready"][2])
        + stat(status_counts["major-update"], "major update needed", PAPER_STATUS_META["major-update"][2])
        + stat(status_counts["technical-note"], "notes / other venues", PAPER_STATUS_META["technical-note"][2])
        + stat(status_counts["archive-or-delete"], "archive / delete", PAPER_STATUS_META["archive-or-delete"][2])
        + '</div>'
        '<div class="controls" role="search">'
        '<label class="visually-hidden" for="search">Search papers</label>'
        '<input id="search" type="search" placeholder="Search by title, abstract, topic, keyword, venue, status or related problem…">'
        f'<div class="pill-row" aria-label="Editorial status">{status_pills}</div>'
        '<div class="control-row">'
        f'<label>Topic <select id="filter-cat">{"".join(cat_options)}</select></label>'
        '<label>Sort by <select id="sort">'
        '<option value="readiness">Editorial readiness</option>'
        '<option value="updated">Recently updated</option>'
        '<option value="title">Title (A–Z)</option>'
        '</select></label>'
        '<button type="button" class="link-btn" id="reset-filters">Reset</button>'
        '</div>'
        '<div id="match-count" class="match-count" aria-live="polite"></div>'
        '</div>'
    )
    (SITE / "papers" / "index.html").write_text(
        page(
            "Papers · Information Theory Problems",
            intro + '<div id="card-list">' + "\n".join(cards) + '</div>'
            '<p id="no-results" class="muted" hidden>No manuscripts match these filters. '
            'Try another search or press Reset.</p>',
            depth=1,
            active="papers",
            extra_js=make_filter_js("manuscripts", default_sort="readiness"),
            description="Searchable index of standalone information theory manuscripts, editorial readiness verdicts, and peer-review reports.",
        ),
        encoding="utf-8",
    )


def main():
    dates = git_last_dates()
    problems = []
    problems_by_id = {}
    for f in sorted((ROOT / "problems").glob("*.md")):
        meta, body = parse_frontmatter(f)
        for key in ("id", "title", "status"):
            if key not in meta:
                fail(f"{f}: missing frontmatter key {key!r}")
        if meta["id"] != f.stem:
            fail(f"{f}: id {meta['id']!r} != filename stem")
        lean_info = load_lean_info(meta)
        upd_paths = [f"problems/{meta['id']}.md"]
        if lean_info:
            upd_paths += [lean_info["file"], lean_info["solution_file"]]
            if lean_info["cert"]:
                upd_paths.append(lean_info["cert"]["file"])
        meta["_updated"] = last_updated(dates, upd_paths, prefixes=(f"attempts/{meta['id']}/",))
        rec = (meta, body, load_attempts(meta["id"]), lean_info)
        problems.append(rec)
        problems_by_id[meta["id"]] = rec

    # Validate solved catalog and build reverse map open_id -> [(solved_entry, relation)]
    solved_entries = []
    open_to_solved = {pid: [] for pid in problems_by_id}
    seen_solved_ids = set()
    for entry in SOLVED_THEOREMS:
        sid = entry["id"]
        if sid in seen_solved_ids:
            fail(f"solved_catalog: duplicate solved id {sid!r}")
        seen_solved_ids.add(sid)
        resolved_decls = []
        for rel_path, decl_name in entry["lean_decls"]:
            line_no, sig = extract_lean_declaration(rel_path, decl_name)
            resolved_decls.append((rel_path, decl_name, line_no, sig))
        for oid in entry["related_open"]:
            if oid not in problems_by_id:
                fail(f"solved_catalog: {sid!r} references unknown open problem {oid!r}")
            open_to_solved[oid].append((entry, "direct"))
        for oid in entry.get("analogous_open", []):
            if oid not in problems_by_id:
                fail(f"solved_catalog: {sid!r} references unknown analogous open problem {oid!r}")
            open_to_solved[oid].append((entry, "analogous"))
        solved_entries.append({**entry, "resolved_decls": resolved_decls})

    papers = load_papers(problems_by_id, dates)
    problem_to_papers = {pid: [] for pid in problems_by_id}
    for pp in papers:
        for pid in pp["related"]:
            problem_to_papers[pid].append(pp)

    n_proved_decls, n_proof_files = count_proved_lean_theorems()

    if SITE.exists():
        shutil.rmtree(SITE)
    (SITE / "problems").mkdir(parents=True)
    (SITE / "solved").mkdir(parents=True)
    shutil.copy(ROOT / "static" / "style.css", SITE / "style.css")

    # Stats
    n_total = len(problems)
    n_open = sum(1 for m, _, _, _ in problems if m["status"] in ("open", "partially-solved"))
    n_solved_open_cat = sum(1 for m, _, _, _ in problems if m["status"] == "solved")
    n_lean = sum(1 for _, _, _, l in problems if l is not None)
    n_certified = sum(
        1 for _, _, _, l in problems
        if l is not None and l["cert"] is not None and l["cert"]["settled_kind"] is None
    )
    n_classical = len(solved_entries)
    n_attempts = sum(len(a) for _, _, a, _ in problems)

    # ------------------------------------------------------------ Open Problems Index
    cat_counts = {}
    for m, _, _, _ in problems:
        c = m.get("category", "uncategorized")
        cat_counts[c] = cat_counts.get(c, 0) + 1

    rows = []
    for meta, _, attempts, lean_info in problems:
        cat = meta.get("category", "uncategorized")
        cat_label = CATEGORY_LABELS.get(cat, cat)
        posed = meta.get("posed_year", "")
        has_cert = bool(lean_info and lean_info["cert"] and lean_info["cert"]["settled_kind"] is None)
        badges = [formal_status_badge(meta["formal_status"])] if meta.get("formal_status") else []
        badges.append(badge(meta["status"]))
        meta_bits = [html.escape(cat_label)]
        if posed:
            meta_bits.append(f"posed {html.escape(posed)}")
        if meta["_updated"]:
            meta_bits.append(f'updated {fmt_date(meta["_updated"])}')
        meta_bits.append(plural(len(attempts), "attempt") if attempts else "no attempts yet")
        n_pap = len(problem_to_papers[meta["id"]])
        if n_pap:
            meta_bits.append(plural(n_pap, "paper"))
        summary = meta.get("summary", "")
        search_blob = " ".join([
            meta["id"], meta["title"], summary, meta.get("posed_by", ""),
            cat, cat_label, " ".join(meta.get("tags", [])),
            "certified" if has_cert else "",
            meta.get("formal_status", ""),
        ]).lower()
        rows.append(
            f'<a class="card" href="problems/{meta["id"]}.html" '
            f'data-cat="{html.escape(cat)}" data-status="{html.escape(meta["status"])}" '
            f'data-cert="{"yes" if has_cert else "no"}" data-updated="{html.escape(meta["_updated"])}" '
            f'data-title="{html.escape(meta["title"].lower())}" data-year="{html.escape(posed)}" '
            f'data-attempts="{len(attempts)}" data-search="{html.escape(search_blob)}">'
            f'<div class="card-top"><h2>{html.escape(meta["title"])}</h2>'
            f'<div class="badges">{"".join(badges)}</div></div>'
            + (f'<p class="card-summary">{html.escape(summary)}</p>' if summary else "")
            + f'<div class="card-meta">{" · ".join(meta_bits)}</div></a>'
        )

    cat_options = [f'<option value="all">All topics ({n_total})</option>'] + [
        f'<option value="{html.escape(k)}">{html.escape(v)} ({cat_counts[k]})</option>'
        for k, v in CATEGORY_LABELS.items() if k in cat_counts
    ]
    n_partial = sum(1 for m, _, _, _ in problems if m["status"] == "partially-solved")
    n_strict_open = sum(1 for m, _, _, _ in problems if m["status"] == "open")
    status_pills = (
        '<button class="pill active" aria-pressed="true" data-filter-status="all">All</button>'
        f'<button class="pill" aria-pressed="false" data-filter-status="open">Open ({n_strict_open})</button>'
        f'<button class="pill" aria-pressed="false" data-filter-status="partially-solved">Partially solved ({n_partial})</button>'
        f'<button class="pill" aria-pressed="false" data-filter-status="solved">Solved ({n_solved_open_cat})</button>'
    )
    intro = (
        '<section class="hero">'
        "<h1>Open Problems in Information Theory</h1>"
        "<p class='lede'>Information theory is the mathematics of communication, compression and secrecy. "
        f"This is a catalog of <strong>{n_open} of its unsolved questions</strong>, each explained in plain language "
        "and stated precisely in <a href=\"about.html#lean\">Lean 4</a>, a language in which computers can check proofs. "
        'In the spirit of <a href="https://www.erdosproblems.com/">erdosproblems.com</a>.</p>'
        '<div class="callout"><strong>New here?</strong> Click any problem to read what it asks, why it matters and what is known. '
        'The <a href="about.html">guide</a> explains the labels and how to contribute; the '
        '<a href="papers/index.html">papers</a> collect write-ups from this project.</div>'
        "</section>"
        '<div class="stats">'
        + stat(n_open, "open or partly solved", "Problems whose status is open or partially solved")
        + stat(n_lean, "stated in Lean 4", "Problems with a frozen, machine-readable Lean statement")
        + stat(n_certified, "with certified bounds", "Problems whose quoted known bounds are proved in Lean")
        + stat(n_attempts, "attempts logged", "Write-ups of partial progress, evidence and dead ends")
        + "</div>"
        + '<div class="controls" role="search">'
        '<label class="visually-hidden" for="search">Search problems</label>'
        '<input id="search" type="search" placeholder="Search by title, topic, author or keyword…">'
        f'<div class="pill-row" aria-label="Status">{status_pills}</div>'
        '<div class="control-row">'
        f'<label>Topic <select id="filter-cat">{"".join(cat_options)}</select></label>'
        '<label>Sort by <select id="sort">'
        '<option value="updated">Recently updated</option>'
        '<option value="title">Title (A–Z)</option>'
        '<option value="oldest">Oldest problems first</option>'
        '<option value="newest">Newest problems first</option>'
        '<option value="attempts">Most attempts</option>'
        '</select></label>'
        '<button type="button" class="link-btn" id="reset-filters">Reset</button>'
        '</div>'
        '<div id="match-count" class="match-count" aria-live="polite"></div>'
        '</div>'
    )
    (SITE / "index.html").write_text(
        page(
            "Open Problems in Information Theory",
            intro + '<div id="card-list">' + "\n".join(rows) + "</div>"
            '<p id="no-results" class="muted" hidden>No problems match these filters. '
            'Try another search or press Reset.</p>',
            depth=0,
            active="open",
            extra_js=make_filter_js("problems", default_sort="updated"),
        ),
        encoding="utf-8",
    )

    # ------------------------------------------------------------ Open Problem Pages
    for meta, body, attempts, lean_info in problems:
        has_cert = bool(lean_info and lean_info["cert"])
        badges = []
        if meta.get("formal_status"):
            badges.append(formal_status_badge(meta["formal_status"]))
        badges.append(badge(meta["status"]))
        parts = [
            '<p class="breadcrumb"><a href="../index.html">← All open problems</a></p>',
            f'<div class="page-head"><h1>{html.escape(meta["title"])}</h1>'
            f'<div class="badges">{"".join(badges)}</div></div>',
        ]
        if meta.get("summary"):
            parts.append(f'<p class="lede summary">{html.escape(meta["summary"])}</p>')
        posed_by, posed_year = meta.get("posed_by", ""), meta.get("posed_year", "")
        cat = meta.get("category", "")
        cat_label = CATEGORY_LABELS.get(cat, cat)
        prov_bits = []
        if posed_by or posed_year:
            prov_bits.append("Posed by " + html.escape(posed_by) + (f", {html.escape(posed_year)}" if posed_year else ""))
        if cat_label:
            prov_bits.append(html.escape(cat_label))
        if meta["_updated"]:
            prov_bits.append(f'Last updated {fmt_date(meta["_updated"])}')
        if meta.get("review"):
            prov_bits.append(f'Statement review: {html.escape(meta["review"])}')
        if prov_bits:
            parts.append(f'<p class="provenance">{" · ".join(prov_bits)}</p>')
        fs = meta.get("formal_status")
        if fs:
            fs_label, fs_desc = FORMAL_STATUS_META[fs]
            note = meta.get("formal_status_note", "")
            extra = f' <span class="muted">({html.escape(note)})</span>' if note else ""
            parts.append(
                f'<div class="formal-status-banner formal-{html.escape(fs)}">'
                f'<strong>{html.escape(fs_label[0].upper() + fs_label[1:])}.</strong> '
                f'{html.escape(fs_desc)}{extra}</div>'
            )

        used_ids = set()
        body_html = md_to_html(body, used_ids)
        toc = [(m.group(1), re.sub(r"<[^>]+>", "", m.group(2)))
               for m in re.finditer(r'<h2 id="([^"]+)">(.*?)</h2>', body_html)]

        tail = []
        rel_papers = problem_to_papers[meta["id"]]
        if rel_papers:
            toc.append(("papers", "Papers"))
            tail.append('<h2 id="papers">Papers about this problem</h2>')
            tail.append(
                '<p class="muted">Draft manuscripts from this project (not peer reviewed). '
                'See the <a href="../papers/index.html">papers page</a> for context.</p>'
            )
            pcards = []
            for pp in rel_papers:
                pdf = f'../papers/{html.escape(pp["slug"])}.pdf' if pp["has_pdf"] else f'../papers/index.html#{html.escape(pp["slug"])}'
                pcards.append(
                    f'<a class="crosslink-card" href="{pdf}">'
                    f'<span class="crosslink-title">{pp["title"]}</span>'
                    f'<span class="crosslink-meta"><span>{"PDF" if pp["has_pdf"] else "Paper"}'
                    f'{" · updated " + fmt_date(pp["updated"]) if pp["updated"] else ""}</span>'
                    f'{paper_status_badge(pp["editorial_status"])}</span></a>'
                )
            tail.append(f'<div class="crosslink-grid">{"".join(pcards)}</div>')

        # Related Solved Theorems (reverse cross-links)
        rel_solved = open_to_solved[meta["id"]]
        if rel_solved:
            toc.append(("related-theorems", "Related theorems"))
            tail.append('<h2 id="related-theorems">Related solved theorems</h2>')
            tail.append(
                '<p class="muted">Classical results with computer-checked Lean proofs that this problem builds on. '
                '<em>Direct</em> means the problem extends the theorem; <em>analogous</em> means it is a similar result in a different setting.</p>'
            )
            cards = []
            for se, rel_kind in rel_solved:
                scat = SOLVED_CATEGORY_LABELS.get(se["category"], se["category"])
                rel_badge = (
                    '<span class="badge badge-solved">direct</span>'
                    if rel_kind == "direct"
                    else '<span class="badge badge-partially-solved">analogous</span>'
                )
                cards.append(
                    f'<a class="crosslink-card" href="../solved/{html.escape(se["id"])}.html">'
                    f'<span class="crosslink-title">{html.escape(se["title"])}</span>'
                    f'<span class="crosslink-meta"><span>{html.escape(scat)}</span>'
                    f'{rel_badge}</span></a>'
                )
            tail.append(f'<div class="crosslink-grid">{"".join(cards)}</div>')

        # Machine-checked Certificate for this open problem (if present)
        if has_cert:
            cert = lean_info["cert"]
            toc.append(("certified-bounds", "Certified bounds"))
            tail.append('<h2 id="certified-bounds">Certified known bounds</h2>')
            cert_url = f'{GITHUB_BLOB}/{cert["file"]}'
            decl_links = ", ".join(
                f'<a href="{cert_url}#L{ln}"><code>{html.escape(dn)}</code></a>'
                for dn, ln in cert["decls"][:12]
            )
            if len(cert["decls"]) > 12:
                decl_links += f' (+{len(cert["decls"]) - 12} more)'
            tail.append(
                '<div class="cert-box">'
                f'<p>The known results quoted for this problem are proved in Lean, about exactly the objects in its formal statement: '
                f'<strong>{plural(len(cert["decls"]), "theorem")}</strong> in '
                f'<a href="{cert_url}"><code>{html.escape(cert["file"])}</code></a>, using only Lean\'s standard axioms. '
                'This shows the formal statement is meaningful; it does not solve the problem.</p>'
                f'<p class="muted small">Theorems: {decl_links}</p>'
                f'<details class="attempt"><summary>Show the certificate\'s Lean source</summary>'
                f'<div class="attempt-body"><pre class="lean-code"><code>{html.escape(cert["code"])}</code></pre></div>'
                '</details></div>'
            )

        if lean_info:
            toc.append(("lean-formalization", "Lean statement"))
            tail.append('<h2 id="lean-formalization">Lean 4 formalization</h2>')
            src_url = f'{GITHUB_BLOB}/{lean_info["file"]}'
            status_line = (
                '<p><span class="badge badge-lean-verified">Lean proof submitted</span> '
                f'See <a href="{GITHUB_BLOB}/{lean_info["solution_file"]}"><code>{html.escape(lean_info["solution_file"])}</code></a>.</p>'
                if lean_info["has_solution"] else ""
            )
            tail.append(
                status_line
                + '<p>The precise, frozen version of this problem is the proposition <code>Statement</code> in '
                f'<a href="{src_url}"><code>{html.escape(lean_info["file"])}</code></a>. '
                'A computer-checked proof of it (or of its negation) settles the formal question. '
                '<a href="../about.html#lean">What is Lean?</a></p>'
                '<details class="attempt"><summary>How to submit a formal proof</summary><div class="attempt-body">'
                f'<p>Add <code>{html.escape(lean_info["solution_file"])}</code> defining '
                f'<code>theorem proof : {html.escape(lean_info["module"])}.Statement</code> (or '
                f'<code>theorem disproof : ¬ {html.escape(lean_info["module"])}.Statement</code>), then run '
                f'<code>python3 scripts/verify_proof.py --verify {html.escape(meta["id"])}</code>. '
                'The script checks the proof type-checks against the frozen statement and uses only standard axioms.</p>'
                '</div></details>'
                f'<details class="attempt" open><summary>Show the Lean statement</summary><div class="attempt-body">'
                f'<pre class="lean-code"><code>{html.escape(lean_info["code"])}</code></pre></div></details>'
            )

        toc.append(("attempts", f"Attempts ({len(attempts)})"))
        tail.append(f'<h2 id="attempts">Attempts ({len(attempts)})</h2>')
        if not attempts:
            tail.append(
                '<p class="muted">No attempts recorded yet. Partial results, surveys, numerical evidence and documented '
                f'dead ends are all welcome; see the <a href="{REPO_URL}/blob/main/AGENTS.md">attempt protocol</a>.</p>'
            )
        else:
            tail.append(
                '<p class="muted">Write-ups by people or AI agents, newest first. Each claim inside is labeled '
                '<em>proved</em>, <em>sketch</em>, <em>heuristic</em> or <em>conjectural</em>; the status shows whether anyone has checked it. '
                '<a href="../about.html#badges">Attempt types explained</a>.</p>'
            )
        for name, ameta, abody in sorted(attempts, key=lambda a: (a[1].get("date", ""), a[0]), reverse=True):
            atype = ameta.get("type", "")
            head = (
                f'<span class="att-who">{html.escape(ameta.get("attempter", "?"))}</span> '
                f'<span class="muted">{html.escape(ameta.get("date", ""))}'
                f'{" · " + html.escape(ameta["model"]) if ameta.get("model") else ""}</span> '
                f'<span class="tag" title="{html.escape(ATTEMPT_TYPE_HELP.get(atype, ""))}">{html.escape(atype)}</span> '
                f'<span class="tag tag-status">{html.escape(ameta.get("status", ""))}</span>'
            )
            tail.append(
                f'<details class="attempt"><summary>{head}</summary>'
                f'<div class="attempt-body prose">{md_to_html(abody)}'
                f'<p class="muted small">Source: <a href="{GITHUB_BLOB}/attempts/{html.escape(meta["id"])}/{html.escape(name)}">'
                f'attempts/{html.escape(meta["id"])}/{html.escape(name)}</a></p>'
                f"</div></details>"
            )

        parts.append(toc_html(toc))
        parts.append(f'<article class="prose">{body_html}</article>')
        parts.extend(tail)
        (SITE / "problems" / f'{meta["id"]}.html').write_text(
            page(f'{meta["title"]} · Open Problems in Information Theory', "\n".join(parts), depth=1,
                 active="open", description=meta.get("summary", "")),
            encoding="utf-8",
        )

    # ------------------------------------------------------------ Solved Problems Index
    solved_cat_counts = {}
    for se in solved_entries:
        c = se["category"]
        solved_cat_counts[c] = solved_cat_counts.get(c, 0) + 1

    solved_rows = []
    for order, se in enumerate(solved_entries):
        cat = se["category"]
        cat_label = SOLVED_CATEGORY_LABELS.get(cat, cat)
        n_decls = len(se["resolved_decls"])
        n_rel = len(se["related_open"]) + len(se.get("analogous_open", []))
        summary = se.get("summary", "")
        search_blob = " ".join([
            se["id"], se["title"], summary, se["authors"], se["reference"],
            cat, cat_label, " ".join(se["tags"]),
            " ".join(dn for _, dn, _, _ in se["resolved_decls"]),
            " ".join(se["related_open"]),
            " ".join(se.get("analogous_open", [])),
        ]).lower()
        solved_rows.append(
            f'<a class="card" href="{html.escape(se["id"])}.html" '
            f'data-cat="{html.escape(cat)}" data-status="solved" data-order="{order}" '
            f'data-title="{html.escape(se["title"].lower())}" data-year="{html.escape(se["year"])}" '
            f'data-search="{html.escape(search_blob)}">'
            f'<div class="card-top"><h2>{html.escape(se["title"])}</h2>'
            f'<div class="badges"><span class="badge badge-lean-verified" title="Proved in Lean 4 with no sorry and standard axioms only">proved in Lean</span></div></div>'
            + (f'<p class="card-summary">{html.escape(summary)}</p>' if summary else "")
            + f'<div class="card-meta">{html.escape(cat_label)} · {html.escape(se["year"])} · '
            f'{plural(n_decls, "Lean theorem")} · related to {plural(n_rel, "open problem")}</div></a>'
        )

    solved_cat_options = [f'<option value="all">All chapters ({n_classical})</option>'] + [
        f'<option value="{html.escape(k)}">{html.escape(v)} ({solved_cat_counts[k]})</option>'
        for k, v in SOLVED_CATEGORY_LABELS.items() if k in solved_cat_counts
    ]

    cert_cards = []
    for meta, _, _, lean_info in problems:
        if lean_info and lean_info["cert"] and lean_info["cert"]["settled_kind"] is None:
            cert = lean_info["cert"]
            cert_url = f'{GITHUB_BLOB}/{cert["file"]}'
            cert_cards.append(
                f'<div class="crosslink-card">'
                f'<a class="crosslink-title" href="../problems/{html.escape(meta["id"])}.html">'
                f'{html.escape(meta["title"])}</a>'
                f'<div class="crosslink-meta">'
                f'<a href="{cert_url}">{plural(len(cert["decls"]), "theorem")}</a>'
                f'{badge(meta["status"])}'
                f'</div></div>'
            )

    solved_intro = (
        '<section class="hero">'
        "<h1>Solved theorems, checked by computer</h1>"
        f"<p class='lede'>{n_classical} classical results of information theory (Shannon's coding theorems, "
        "entropy inequalities, coding bounds and more, from textbooks such as Cover &amp; Thomas and El Gamal &amp; Kim) "
        "with proofs written in Lean 4 and checked by computer. They are the toolkit the "
        '<a href="../index.html">open problems</a> build on, and each one links to the open problems it relates to.</p>'
        '<div class="callout"><strong>What "checked by computer" means here:</strong> '
        f"{n_proved_decls} Lean theorems across {n_proof_files} files, with no <code>sorry</code> (unfinished proofs) "
        "and no axioms beyond Lean's standard three. Every file is re-checked by Lean's independent kernel checker. "
        '<a href="../about.html#lean">More about Lean</a>.</div>'
        "</section>"
        '<div class="stats">'
        + stat(n_classical, "classical theorems")
        + stat(n_proved_decls, "Lean theorems proved")
        + stat(n_proof_files, "Lean proof files")
        + stat(f"{n_certified}/{n_total}", "open problems with certified bounds")
        + "</div>"
        '<div class="controls" role="search">'
        '<label class="visually-hidden" for="search">Search theorems</label>'
        '<input id="search" type="search" placeholder="Search by name, author, chapter, Lean name or related problem…">'
        '<div class="control-row">'
        f'<label>Chapter <select id="filter-cat">{"".join(solved_cat_options)}</select></label>'
        '<label>Sort by <select id="sort">'
        '<option value="catalog">Textbook order</option>'
        '<option value="title">Title (A–Z)</option>'
        '<option value="oldest">Oldest first</option>'
        '<option value="newest">Newest first</option>'
        '</select></label>'
        '<button type="button" class="link-btn" id="reset-filters">Reset</button>'
        '</div>'
        '<div id="match-count" class="match-count" aria-live="polite"></div>'
        '</div>'
    )

    cert_section = (
        f'<h2 id="certified">Certified known bounds on open problems ({n_certified}/{n_total})</h2>'
        '<p class="muted">For these open problems, the partial results quoted on the problem page (for example, '
        '"the answer lies between A and B") are themselves proved in Lean, about exactly the objects in the frozen statement. '
        'This checks that each formal statement is meaningful; it does not solve the problem.</p>'
        f'<div class="crosslink-grid">{"".join(cert_cards)}</div>'
    )

    (SITE / "solved" / "index.html").write_text(
        page(
            "Solved Theorems in Information Theory, Checked in Lean 4",
            solved_intro + '<div id="card-list">' + "\n".join(solved_rows) + "</div>"
            '<p id="no-results" class="muted" hidden>No theorems match. Try another search or press Reset.</p>'
            + cert_section,
            depth=1,
            active="solved",
            extra_js=make_filter_js("theorems", default_sort="catalog"),
        ),
        encoding="utf-8",
    )

    # ------------------------------------------------------------ Individual Solved Theorem Pages
    for se in solved_entries:
        cat_label = SOLVED_CATEGORY_LABELS.get(se["category"], se["category"])
        sparts = [
            '<p class="breadcrumb"><a href="index.html">← All solved theorems</a></p>',
            f'<div class="page-head"><h1>{html.escape(se["title"])}</h1>'
            f'<div class="badges"><span class="badge badge-lean-verified">proved in Lean</span></div></div>',
        ]
        if se.get("summary"):
            sparts.append(f'<p class="lede summary">{html.escape(se["summary"])}</p>')
        sparts += [
            f'<p class="provenance">{html.escape(se["authors"])} ({html.escape(se["year"])}) · '
            f'{html.escape(cat_label)} · {html.escape(se["reference"])}</p>',
            '<article class="prose">',
            '<h2 id="statement">Statement</h2>',
            md_to_html(se["statement"]),
            '<h2 id="proof">How the proof works</h2>',
            md_to_html(se["proof_notes"]),
            '</article>',
            f'<h2 id="lean">Lean declarations ({len(se["resolved_decls"])})</h2>',
            '<p class="muted">The key theorems in the Lean library. Each is compiled with Lean 4, uses only the standard axioms '
            '<code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>, and is re-checked by '
            '<code>leanchecker</code>. Click a name to see the full proof on GitHub.</p>',
        ]

        decl_items = []
        for rel_path, decl_name, line_no, sig in se["resolved_decls"]:
            url = f"{GITHUB_BLOB}/{rel_path}#L{line_no}"
            mod_name = rel_path.replace("lean/", "").replace(".lean", "").replace("/", ".")
            decl_items.append(
                "<li>"
                '<div class="decl-head">'
                f'<a href="{url}"><strong><code>{html.escape(decl_name)}</code></strong></a>'
                f'<span class="muted small">{html.escape(mod_name)}, line {line_no}</span>'
                "</div>"
                f'<pre class="lean-code decl-sig"><code>{html.escape(sig)}</code></pre>'
                "</li>"
            )
        sparts.append(f'<ul class="decl-list">{"".join(decl_items)}</ul>')

        direct_open = se["related_open"]
        analog_open = se.get("analogous_open", [])
        n_total_open_links = len(direct_open) + len(analog_open)
        if n_total_open_links:
            sparts.append(f'<h2 id="open">Related open problems ({n_total_open_links})</h2>')
            sparts.append(
                '<p class="muted">Open problems that build on, generalize, or are analogous to this theorem.</p>'
            )
            ocards = []
            for oid, rel_kind in [(o, "direct") for o in direct_open] + [(o, "analogous") for o in analog_open]:
                ometa, _, _, olean = problems_by_id[oid]
                ocat = CATEGORY_LABELS.get(ometa.get("category", ""), ometa.get("category", ""))
                kind_tag = (
                    ' <span class="badge badge-partially-solved">analogous</span>'
                    if rel_kind == "analogous"
                    else ""
                )
                ocards.append(
                    f'<a class="crosslink-card" href="../problems/{html.escape(oid)}.html">'
                    f'<span class="crosslink-title">{html.escape(ometa["title"])}</span>'
                    f'<span class="crosslink-meta"><span>{html.escape(ocat)}</span>'
                    f'<span>{kind_tag}{badge(ometa["status"])}</span></span></a>'
                )
            sparts.append(f'<div class="crosslink-grid">{"".join(ocards)}</div>')

        (SITE / "solved" / f'{se["id"]}.html').write_text(
            page(
                f'{se["title"]} · Solved Theorems in Lean 4',
                "\n".join(sparts),
                depth=1,
                active="solved",
                description=se.get("summary", ""),
            ),
            encoding="utf-8",
        )

    build_papers(papers, problems_by_id)
    build_about(n_total, n_open, n_lean, n_certified, n_classical, len(papers))

    # Post-render privacy guard: refuse any file:// or local home-directory path anywhere in site/
    for html_file in sorted(SITE.rglob("*.html")):
        rendered = html_file.read_text(encoding="utf-8")
        if re.search(r"file://", rendered, flags=re.I) or "/Users/" in rendered:
            fail(f"local path / file:// leak detected in rendered HTML: {html_file}")

    print(
        f"built site/ — {n_total} open-catalog problems ({n_open} open/partial, {n_solved_open_cat} solved, "
        f"{n_lean} Lean 4 formalized, {n_certified} certified), "
        f"{n_classical} classical solved theorems ({n_proved_decls} source-level theorem/lemma declarations across {n_proof_files} modules), "
        f"{n_attempts} attempts, {len(papers)} papers"
        + ("" if dates else " [no git history: dates omitted]")
    )


if __name__ == "__main__":
    main()
