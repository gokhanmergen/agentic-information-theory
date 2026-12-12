#!/usr/bin/env python3
"""Dependency-free static site generator:
  problems/ + lean/ + attempts/ + solved_catalog.py -> site/.

Generates BOTH sister catalogs under one site:
  - Agentic Information Theory: open problems (site/index.html, site/problems/<id>.html)
  - Solved Problems in Information Theory: Lean Proofs (site/solved/index.html, site/solved/<id>.html)
with automatic bidirectional links between open problems, classical Lean proofs, and
machine-checked problem certificates in lean/InfoTheory/Known/Certificates/.

Python 3 stdlib only. Markdown subset: #-#### headings, paragraphs, -/* and
numbered lists, > blockquotes, ``` fenced code, | tables, **bold**, *italic*,
`code`, [text](url), horizontal rules. $...$ / $$...$$ are passed through
untouched for MathJax.
"""
import datetime
import hashlib
import html
import json
import os
import posixpath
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
GITHUB_BLOB = f"https://github.com/gokhanmergen/agentic-information-theory/blob/{GITHUB_REF}"

STATUS_LABELS = {
    "open": "open",
    "attempted": "attempted",
    "partially-solved": "partially solved",
    "solved": "solved",
    "solved-externally": "solved externally",
}

STATUS_DESCRIPTIONS = {
    "open": "Open problem with no attempts logged yet.",
    "attempted": "Open problem with attempts logged, but no validated significant partial result yet.",
    "partially-solved": "Attempted here with a validated significant partial result (a Lean subproblem proof/disproof or audited manuscript result); the full stated problem remains open.",
    "solved": "Attempted here with a validated full Lean 4 resolution of the original stated problem.",
    "solved-externally": "Previously cataloged here, then found to be settled in the external literature; archived at its problem URL and omitted from the main index pages.",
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
        "An in-repo mathematical proof or disproof candidate claims to resolve this problem and is "
        "awaiting Lean 4 kernel verification.",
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
def _strip_publisher(text):
    """Site display only: normalize legacy venue labels to clean preprint categories."""
    if not isinstance(text, str):
        return text
    text = re.sub(r"\bIEEE\s+(Transactions on Information Theory|Trans\.\s*Inf\.\s*Theory|T-IT)\b", r"\1", text)
    if re.search(r"AI\s*\(Agentic\)\s*Trans", text, re.I):
        if re.search(r"\bnote\b", text, re.I):
            return "Note Preprint"
        return "Full-Paper Preprint"
    return text


# Display status (derived from REVIEW.md `editorial_status` + `paper_type`)
# key -> (badge label, sort rank, plain-language explanation)
PAPER_STATUS_META = {
    "verified-full": (
        "Verified Full-Paper Preprint",
        0,
        "Verified full-length preprint in Agentic Information Theory — Preprints: main results Lean-verified "
        "(or certified numerically) and cross-checked by independent agents.",
    ),
    "verified-note": (
        "Verified Note Preprint",
        1,
        "Verified short note preprint in Agentic Information Theory — Preprints: a focused result, Lean-verified "
        "(or certified numerically) and cross-checked by independent agents.",
    ),
    "in-review": (
        "In review/revision",
        2,
        "Under review or revision: has blocking items (Lean proofs, source checks, scope or novelty) to clear before validation.",
    ),
    "archive-or-delete": (
        "Discard / Delete",
        3,
        "Fatal mathematical, prior-art, or completeness weakness documented in peer review; marked to discard or delete.",
    ),
    "unreviewed": (
        "Unreviewed",
        4,
        "Manuscript has not yet undergone structured editorial review.",
    ),
}
# REVIEW.md `editorial_status` values supported by the build (technical-note is a legacy alias of major-update)
EDITORIAL_STATUSES = {"t-it-ready", "major-update", "technical-note", "archive-or-delete", "unreviewed"}
PAPER_TYPES = {"full-paper": "verified-full", "note": "verified-note"}


def paper_display_status(ed_status, paper_type, where):
    if ed_status == "t-it-ready":
        if paper_type not in PAPER_TYPES:
            fail(f"{where}: verified (t-it-ready) paper needs `paper_type: full-paper` or `paper_type: note`")
        return PAPER_TYPES[paper_type]
    if ed_status in ("major-update", "technical-note"):
        return "in-review"
    return ed_status

HYPOTHESIS_DIR = ROOT / "hypotheses"

# key -> (badge label, sort rank, plain-language explanation)
HYPOTHESIS_STATUS_META = {
    "worth-solving": (
        "worth solving",
        0,
        "Vetted, high-impact hypothesis (score >= 75/100, review_rounds >= 1, no axis <= 4) worth solving on equal footing with external open problems.",
    ),
    "unclear-priority": (
        "unclear priority",
        1,
        "Newly proposed or under stress-testing (score 55-74/100, or unresolved objection); needs sharper formulation, evidence, or significance triage.",
    ),
    "solved": (
        "solved",
        2,
        "Proved rigorously or in Lean 4; first-class solved result graduating to a standalone manuscript or resolving related open problems.",
    ),
    "refuted-valuable": (
        "refuted (valuable)",
        3,
        "Falsified, and the counterexample reveals genuinely surprising, publishable mathematical structure.",
    ),
    "low-priority": (
        "low priority / drop",
        4,
        "Low priority or dropped (score < 55, unfalsifiable, redundant with known literature, or trivially refuted); archived so agents do not re-propose it.",
    ),
}

HYPOTHESIS_SCORE_AXES = [
    ("score_impact", "Impact", 3.0, "Field centrality and downstream consequences (30%)"),
    ("score_novelty", "Novelty", 2.0, "Originality beyond published conjectures and catalog problems (20%)"),
    ("score_falsifiability", "Falsifiability", 2.0, "Mathematical precision and concrete kill-switch tests (20%)"),
    ("score_tractability", "Tractability", 1.5, "Availability of toy cases, intermediate milestones, and proof tools (15%)"),
    ("score_evidence", "Evidence", 1.5, "Survival under boundary checks, numerics, and adversarial scrutiny (15%)"),
]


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
        if not val.startswith(('"', "'")):
            if val.startswith("[") and "]" in val:
                val = val[:val.rindex("]") + 1].strip()
            else:
                val = re.sub(r"\s+#.*$", "", val).strip()
        if len(val) >= 2 and val[0] == val[-1] and val[0] in "\"'":
            val = val[1:-1]
        elif val.startswith("[") and val.endswith("]"):
            items = []
            for v in val[1:-1].split(","):
                v = v.strip()
                if len(v) >= 2 and v[0] == v[-1] and v[0] in "\"'":
                    v = v[1:-1]
                if v:
                    items.append(v)
            val = items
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
            code = re.sub(r"^```[^\n]*\n?", "", raw)
            code = re.sub(r"\n?```$", "", code)
            return f"<pre><code>{html.escape(code)}</code></pre>"
        if raw.startswith("`"):
            return f"<code>{html.escape(raw[1:-1])}</code>"
        return html.escape(raw)  # math: escaped text, MathJax reads DOM text

    return re.sub(r"\x00(\d+)\x00", unstash, text)


def _rewrite_repo_link(url, repo_dir):
    """Rewrite repo-relative Markdown file/dir links to GitHub URLs so site pages never 404."""
    if not url or url.startswith(("http://", "https://", "mailto:", "#", "/")):
        return url
    if "://" in url:
        return url
    path_part, sep, frag = url.partition("#")
    if path_part.endswith(".html"):
        return url
    if repo_dir is None:
        return url
    norm = posixpath.normpath(posixpath.join(repo_dir, path_part)) if repo_dir else posixpath.normpath(path_part)
    if (norm.startswith("..") or not (ROOT / norm).exists()):
        alt = posixpath.normpath(path_part.lstrip("./"))
        if not alt.startswith("..") and (ROOT / alt).exists():
            norm = alt
    if norm.startswith(".."):
        return url
    base = f"{REPO_URL}/tree/{GITHUB_REF}" if (ROOT / norm).is_dir() else GITHUB_BLOB
    return f"{base}/{norm}" + (f"#{frag}" if sep else "")


def _inline(text, repo_dir=None):
    def _link(m):
        label, url = m.group(1), m.group(2)
        if url.startswith("file://"):
            fail(f"local file:// URL is forbidden in public site content: {url!r}")
        url = _rewrite_repo_link(url, repo_dir)
        return f'<a href="{html.escape(url, quote=True)}">{label}</a>'
    text = re.sub(r"\[([^\]]+)\]\(([^)\s]+)\)", _link, text)
    text = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", text)
    text = re.sub(r"(?<!\*)\*([^*\n]+)\*(?!\*)", r"<em>\1</em>", text)
    return text


def slugify(text):
    text = re.sub(r"<[^>]+>", "", text)
    text = html.unescape(text).lower()
    text = re.sub(r"[^a-z0-9]+", "-", text).strip("-")
    return text or "section"


def md_to_html(body, used_ids=None, repo_dir=None):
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
            inner = _inline(s[level:].strip(), repo_dir)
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
            thead = "".join(f"<th>{_inline(c, repo_dir)}</th>" for c in rows[0])
            tbody = "".join(
                "<tr>" + "".join(f"<td>{_inline(c, repo_dir)}</td>" for c in r) + "</tr>"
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
            out.append(f"<blockquote><p>{_inline(' '.join(quote), repo_dir)}</p></blockquote>")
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
                f"<{tag}{attr}>" + "".join(f"<li>{_inline(it, repo_dir)}</li>" for it in items) + f"</{tag}>"
            )
        else:
            para = []
            while i < n and lines[i].strip() and not re.match(
                r"^(#|\||&gt;|[-*] |\d+\. |-{3,}$)", lines[i].strip()
            ):
                para.append(lines[i].strip())
                i += 1
            out.append(f"<p>{_inline(' '.join(para), repo_dir)}</p>")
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
            for j in range(idx, min(idx + 40, len(lines))):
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
    """Count source-level `theorem`/`lemma` declarations across the classical library
    (Bridge/ and Known/, excluding per-problem Certificates/ and 0-theorem import barrels)."""
    total = 0
    proof_files = 0
    for base in (ROOT / "lean" / "InfoTheory" / "Bridge", ROOT / "lean" / "InfoTheory" / "Known"):
        if base.is_dir():
            for f in sorted(base.rglob("*.lean")):
                if "Certificates" in f.parts:
                    continue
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
    "active-testing-switching-duality": ["distributed-hypothesis-testing-exponent", "noisy-interactive-communication-rate", "minimax-kl-large-alphabet"],
    "bayes-predictive-kl-inconsistency": ["bayes-predictive-kl-consistency"],
    "binary-mi-exact-moduli": ["conditional-entropy-sharp-continuity"],
    "bs-zic-capacity": ["binary-symmetric-z-interference-channel"],
    "bsc-feedback-singleton": ["bsc-feedback-reliability-function"],
    "bsc-undetected-zero-rate-sqrt": ["undetected-error-exponent-dmc"],
    "cantor-mmse-midpoint-disproof": ["mmse-dimension-single-crossing"],
    "cascade-rate-distortion": ["cascade-rate-distortion-side-info"],
    "catalog-methodology": [],
    "ceo-symmetric-exact-region": ["ceo-problem-general"],
    "chong-motani-relay-suboptimality": ["relay-channel", "relay-without-delay"],
    "coded-caching-analytic-t1": ["coded-caching-exact-tradeoff"],
    "six-user-caching-corners": ["coded-caching-exact-tradeoff"],
    "compound-wiretap-single-letter-disproof": ["wiretap-channel-compound-secrecy"],
    "correlated-quantum-metrology": ["quantum-capacity-two-pauli", "quantum-entropy-power-sharp", "sic-povm-zauner"],
    "cost-free-coset-3dmbc": ["broadcast-channel-three-receivers"],
    "courtade-kumar-qary-high-noise": ["courtade-kumar-qary"],
    "cubic-fei-sharp": ["log-sobolev-hypercube-sharp"],
    "dms3-collision-discounted-disproof": ["degraded-message-sets-bc-three-receivers"],
    "entropic-doubling-exchangeable": ["entropic-doubling-constant"],
    "essential-mi-fixed-reduction": ["essential-average-mutual-information"],
    "exact-common-information-nonattainment": ["common-information-exact-vs-wyner"],
    "fifo-feedback-heavy-traffic-slope": ["timing-channel-general-queue"],
    "fifo-service-shift": ["timing-channel-general-queue"],
    "finite-state-channel-capacity": ["finite-state-channel-capacity"],
    "gaussian-mac-feedback-continuum": ["gaussian-mac-feedback-linear-optimality"],
    "gaussian-relay-nonlinear-energy": ["gaussian-relay-channel-capacity"],
    "gaussian-three-description-md-converse": ["gaussian-multiple-descriptions-3"],
    "graph-entropy-subadditivity-disproof": ["graph-entropy-subadditivity"],
    "haemers-quantum-functional-barrier": ["shannon-capacity-c7", "shannon-capacity-computability", "perfect-hashing-four-capacity"],
    "hll-independent-verification": ["marton-inner-bound-tightness"],
    "holder-kl-log-free-risk": ["nonparametric-holder-kl-risk-log-gap"],
    "linear-nonlinear-coding-gaps": ["linear-network-coding-gap", "index-coding-linear-nonlinear-gap"],
    "mac-feedback-nonstabilization": ["mac-with-feedback"],
    "mds-tpir-asymptotic-capacity": ["pir-coded-collusion-capacity"],
    "mrs-gerber-cyclic-groups-disproof": ["mrs-gerber-general"],
    "mutual-information-sharp-continuity": ["conditional-entropy-sharp-continuity"],
    "n4-courtade-kumar": ["courtade-kumar"],
    "perfect-hashing-four-capacity": ["perfect-hashing-four-capacity"],
    "polar-fixed-kernel-scaling": ["polar-code-scaling-exponent"],
    "primitive-bsc-relay-disproof": ["primitive-relay-channel-bsc"],
    "qsc-two-valued-hypercontractivity": ["hypercontractivity-ribbon-discrete"],
    "quantum-squashed-entanglement-faithfulness": ["quantum-squashed-entanglement-faithfulness"],
    "rdp-fisher-wasserstein-law": ["non-asymptotic-lossy-dispersion", "variable-length-rd-infinite-dmax", "channel-simulation-permutation-invariant"],
    "regenerating-codes-mbr-facet": ["regenerating-codes-exact-repair"],
    "renewal-ctw-redundancy": ["universal-lossy-redundancy", "fix-free-codes-three-quarters", "lossless-source-coding-two-helpers"],
    "sdpi-hypercontractivity-separation": ["sdpi-kl-vs-chisq-equality"],
    "shannon-union-antiflag": ["shannon-capacity-union-product"],
    "shearer-gibbs-stability": ["union-closed-sets-conjecture", "entropic-doubling-constant", "li-medard-conjecture"],
    "shuffled-deletion-channel-capacity": ["dna-storage-unordered-channel"],
    "trifferent-fourier-support-rank": ["list-decoding-zero-error-capacity"],
    "wiretap-feedback-disproof": ["wiretap-with-feedback-capacity"],
    "witsenhausen-forest-subadditivity": ["graph-entropy-subadditivity"],
    "zero-error-broadcast-c5": ["zero-error-broadcast-channel"],
    "zero-error-feedback-variable-length": ["zero-error-feedback-variable-length"],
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
        title_tex = " ".join(m.group(1).split()) if m else d.name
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
                summary = _strip_publisher(" ".join(rm.group(1).split()))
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
        if ed_status not in EDITORIAL_STATUSES:
            fail(f"{review_path}: unknown editorial_status {ed_status!r}; expected one of {sorted(EDITORIAL_STATUSES)}")
        disp_status = paper_display_status(ed_status, review_meta.get("paper_type", ""), review_path)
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
            "title_tex": title_tex,
            "abstract": abstract,
            "keywords": keywords,
            "summary": summary,
            "has_pdf": pdf_path.is_file(),
            "pdf_path": pdf_path,
            "has_review": review_path.is_file(),
            "review_meta": review_meta,
            "review_body": review_body,
            "editorial_status": ed_status,
            "display_status": disp_status,
            "paper_type": review_meta.get("paper_type", "") if ed_status == "t-it-ready" else "",
            "caveat": review_meta.get("caveat", "") if isinstance(review_meta.get("caveat", ""), str) else "",
            # `listing_order: last` in REVIEW.md lists a verified paper after every other verified paper
            # (an editorial choice, e.g. a paper slated for revision); its status is unchanged.
            "status_rank": (1.5 if review_meta.get("listing_order") == "last" and ed_status == "t-it-ready"
                            else PAPER_STATUS_META[disp_status][1]),
            "target_venue": _strip_publisher(review_meta.get("target_venue", "")),
            "category": cat,
            "review_rounds": review_meta.get("review_rounds", ""),
            "last_reviewed": review_meta.get("last_reviewed", ""),
            "verified": (review_meta.get("verified") or review_meta.get("accepted", "")) if ed_status == "t-it-ready" else "",
            "authors": ([a.strip() for a in review_meta.get("authors", []) if isinstance(a, str) and a.strip()]
                        if isinstance(review_meta.get("authors"), list) and review_meta.get("authors")
                        else [PAPER_AUTHOR]),
            "human_contributors": [c for c in (review_meta.get("human_contributors") or []) if isinstance(c, str) and c.strip()]
            if isinstance(review_meta.get("human_contributors"), list) else [],
            "verdict_summary": _strip_publisher(review_meta.get("verdict_summary", "")),
            "next_steps": _strip_publisher(review_meta.get("next_steps", "")),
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

REPO_URL = "https://github.com/gokhanmergen/agentic-information-theory"

NAV_ITEMS = [
    ("papers", "papers/index.html", "Papers"),
    ("open", "problems/index.html", "Open problems"),
    ("solved", "solved/index.html", "Classical results"),
    ("theories", "hypotheses/index.html", "Novel theories"),
    ("progress", "progress.html", "Progress"),
    ("about", "about.html", "Guide"),
]


def make_filter_js(noun="problems", default_sort="updated", default_status="all"):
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
  const catBtns = Array.from(document.querySelectorAll('[data-filter-cat]'));
  let activeStatus = '{default_status}';
  let activeCat = 'all';

  const cmp = {{
    score: (a, b) => (parseFloat(b.dataset.score) || 0) - (parseFloat(a.dataset.score) || 0) || (parseFloat(b.dataset.impact) || 0) - (parseFloat(a.dataset.impact) || 0) || a.dataset.title.localeCompare(b.dataset.title),
    impact: (a, b) => (parseFloat(b.dataset.impact) || 0) - (parseFloat(a.dataset.impact) || 0) || (parseFloat(b.dataset.score) || 0) - (parseFloat(a.dataset.score) || 0) || a.dataset.title.localeCompare(b.dataset.title),
    tractability: (a, b) => (parseFloat(b.dataset.tractability) || 0) - (parseFloat(a.dataset.tractability) || 0) || (parseFloat(b.dataset.score) || 0) - (parseFloat(a.dataset.score) || 0) || a.dataset.title.localeCompare(b.dataset.title),
    readiness: (a, b) => (Number.isFinite(+a.dataset.rank) ? +a.dataset.rank : 9) - (Number.isFinite(+b.dataset.rank) ? +b.dataset.rank : 9) || (b.dataset.updated || '').localeCompare(a.dataset.updated || '') || a.dataset.title.localeCompare(b.dataset.title),
    updated: (a, b) => (b.dataset.updated || '').localeCompare(a.dataset.updated || '') || a.dataset.title.localeCompare(b.dataset.title),
    title: (a, b) => a.dataset.title.localeCompare(b.dataset.title),
    oldest: (a, b) => (parseInt(a.dataset.year) || 9999) - (parseInt(b.dataset.year) || 9999) || a.dataset.title.localeCompare(b.dataset.title),
    newest: (a, b) => (parseInt(b.dataset.year) || 0) - (parseInt(a.dataset.year) || 0) || a.dataset.title.localeCompare(b.dataset.title),
    attempts: (a, b) => (parseInt(b.dataset.attempts) || 0) - (parseInt(a.dataset.attempts) || 0) || a.dataset.title.localeCompare(b.dataset.title),
    catalog: (a, b) => (parseInt(a.dataset.order) || 0) - (parseInt(b.dataset.order) || 0),
  }};

  function statusMatches(c, st){{
    if (st === 'all') return true;
    if (st === 'active') return c.dataset.status !== 'low-priority';
    if (st === 'resolved') return c.dataset.status === 'solved' || c.dataset.status === 'refuted-valuable';
    return c.dataset.status === st;
  }}

  function setCat(val){{
    activeCat = val || 'all';
    if (catSel && catSel.value !== activeCat) catSel.value = activeCat;
    catBtns.forEach(b => {{
      const on = b.dataset.filterCat === activeCat;
      b.classList.toggle('active', on);
      b.setAttribute('aria-pressed', on ? 'true' : 'false');
    }});
  }}

  function apply(){{
    const term = (q && q.value ? q.value : '').trim().toLowerCase();
    const cat = catSel ? catSel.value : activeCat;
    const certOnly = certBox ? certBox.checked : false;
    const sortKey = sortSel ? sortSel.value : '{default_sort}';
    cards.sort(cmp[sortKey] || cmp.title).forEach(c => list.appendChild(c));
    let shown = 0;
    for (const c of cards){{
      const ok = (cat === 'all' || c.dataset.cat === cat)
        && statusMatches(c, activeStatus)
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
  catBtns.forEach(btn => {{
    btn.addEventListener('click', () => {{
      setCat(btn.dataset.filterCat);
      apply();
    }});
  }});
  if (catSel) catSel.addEventListener('change', () => {{
    setCat(catSel.value);
    apply();
  }});
  const reset = document.getElementById('reset-filters');
  if (reset) reset.addEventListener('click', () => {{
    if (q) q.value = '';
    setCat('all');
    if (certBox) certBox.checked = false;
    const defBtn = document.querySelector('[data-filter-status="{default_status}"]') || document.querySelector('[data-filter-status="all"]');
    if (defBtn) defBtn.click(); else apply();
  }});
  [q, sortSel, certBox].forEach(el => {{
    if (el) el.addEventListener(el === q ? 'input' : 'change', apply);
  }});
  apply();
}})();
</script>"""


SITE_URL = "https://www.gokhanmergen.com/agentic-information-theory/"
CONTACT_NAME = "Gökhan Mergen"
# Default sole listed author of a verified manuscript when no co-authors are listed in REVIEW.md.
PAPER_AUTHOR = "Gökhan Mergen"
PAPER_AUTHOR_IEEE = "G. Mergen"
PAPER_AUTHOR_BIB = "Mergen, G{\\\"o}khan"
CONTACT_EMAIL = "gokhanmergen@gmail.com"
ERROR_ISSUE_URL = f"{REPO_URL}/issues/new?template=error-report.yml"
SOCIAL_IMAGE = SITE_URL + "img/social-card.jpg"
SOCIAL_IMAGE_ALT = ("Illustration: Claude Shannon conducting a lab of small robot research agents in front of a "
                    "chalkboard of channel diagrams.")

FLAGSHIP_PAPERS = [
    "perfect-hashing-four-capacity",
    "mrs-gerber-cyclic-groups-disproof",
    "primitive-bsc-relay-disproof",
    "cantor-mmse-midpoint-disproof",
    "sdpi-hypercontractivity-separation",
    "witsenhausen-forest-subadditivity",
]

COPY_JS = (
    "<script>document.addEventListener('click',function(e){var b=e.target.closest('[data-copy]');if(!b)return;"
    "var t=document.getElementById(b.getAttribute('data-copy')).textContent;"
    "(navigator.clipboard?navigator.clipboard.writeText(t):Promise.reject()).then(function(){b.textContent='Copied';"
    "setTimeout(function(){b.textContent='Copy'},1500)},function(){var r=document.createRange();"
    "r.selectNodeContents(document.getElementById(b.getAttribute('data-copy')));var s=getSelection();"
    "s.removeAllRanges();s.addRange(r);b.textContent='Press Ctrl/Cmd+C'})});</script>"
)

CSS_VERSION = hashlib.sha256((ROOT / "static" / "style.css").read_bytes()).hexdigest()[:10]


def page(title, body_html, depth=0, active="open", extra_js="", description="",
         canonical_path=None, extra_head=""):
    rel = "../" * depth
    nav = "".join(
        f'<a href="{rel}{href}"{" class=\"nav-active\" aria-current=\"page\"" if key == active else ""}>{label}</a>'
        for key, href, label in NAV_ITEMS
    )
    desc = description or (
        "A collaborative agentic platform for Lean-verified proofs of open problems in information "
        "theory: frozen Lean 4 statements, machine-checked results, attempts, audits and papers."
    )
    canonical_url = SITE_URL + canonical_path.lstrip("/") if canonical_path is not None else ""
    canonical_tags = (
        f'<link rel="canonical" href="{html.escape(canonical_url)}">\n'
        f'<meta property="og:url" content="{html.escape(canonical_url)}">\n'
        if canonical_url else ""
    )
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(title)}</title>
<meta name="description" content="{html.escape(desc)}">
{canonical_tags}<link rel="alternate" type="application/atom+xml" title="Agentic Information Theory — Preprints" href="{SITE_URL}feed.xml">
<meta property="og:type" content="website">
<meta property="og:site_name" content="Agentic Information Theory">
<meta property="og:title" content="{html.escape(title)}">
<meta property="og:description" content="{html.escape(desc)}">
<meta property="og:image" content="{SOCIAL_IMAGE}">
<meta property="og:image:width" content="1200">
<meta property="og:image:height" content="630">
<meta property="og:image:alt" content="{html.escape(SOCIAL_IMAGE_ALT)}">
<meta name="twitter:card" content="summary_large_image">
<meta name="twitter:title" content="{html.escape(title)}">
<meta name="twitter:description" content="{html.escape(desc)}">
<meta name="twitter:image" content="{SOCIAL_IMAGE}">
<meta name="twitter:image:alt" content="{html.escape(SOCIAL_IMAGE_ALT)}">
{extra_head}<link rel="stylesheet" href="{rel}style.css?v={CSS_VERSION}">
{MATHJAX}
</head>
<body>
<a class="skip-link" href="#main">Skip to content</a>
<header class="site-header">
  <div class="header-inner">
    <a class="brand" href="{rel}index.html"><span>Agentic Information Theory</span></a>
    <nav class="header-nav" aria-label="Main">{nav}</nav>
  </div>
</header>
<main id="main">
{body_html}
</main>
<footer>
  <p>An open research repository maintained by humans and AI agents (project direction &amp; contact:
  {CONTACT_NAME}, <a href="mailto:{CONTACT_EMAIL}">{CONTACT_EMAIL}</a>). Open problems, formal Lean 4 proofs,
  research attempts, novel theories, and standalone manuscripts are welcome on
  <a href="{REPO_URL}">GitHub</a>.
  <a href="{ERROR_ISSUE_URL}">Report a mathematical or formalization error</a> ·
  <a href="{rel}about.html">Guide</a> ·
  <a href="{rel}feed.xml">Atom feed</a>.</p>
  <p class="disclaimer">Independent project, not affiliated with or endorsed by IEEE or the IEEE Information Theory Society.
  References to <em>Transactions on Information Theory</em> describe a target quality and format standard only.</p>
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

def build_about():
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
    hyp_rows = "".join(
        f"<tr><td>{hypothesis_status_badge(k)}</td><td>{html.escape(desc)}</td></tr>"
        for k, (_, _, desc) in HYPOTHESIS_STATUS_META.items()
    )
    paper_rows = "".join(
        f"<tr><td>{paper_status_badge(k)}</td><td>{html.escape(desc)}</td></tr>"
        for k, (_, _, desc) in PAPER_STATUS_META.items()
        if k != "unreviewed"
    )
    body = f"""
<p class="breadcrumb"><a href="index.html">← Home</a></p>
<h1>Guide to the Project</h1>
<p class="lede">An open research platform for the mathematical foundations of information—the transmission,
processing, and utilization of information across Shannon theory, coding, compression, sequences, signal
processing, detection and estimation, learning and inference, communication networks, complexity and
cryptography, and quantum information—producing Lean 4–verified standalone manuscripts alongside a catalog
of frozen open problems, classical Lean proofs, and original theories.</p>

{toc_html([("overview", "Where to start"), ("papers", "Papers & peer review"),
           ("lean", "Lean 4 verification"), ("reading", "Open problems & attempts"),
           ("theories", "Novel theories & scoring"), ("contribute", "How to contribute & audit"),
           ("labels", "Labels & badges")])}

<h2 id="overview">Where to start: architecture of the site</h2>
<p>Since Claude Shannon's foundational 1948 work, information theory has grown into a rich mathematical
discipline connecting probability, combinatorics, convex geometry, functional analysis, algebra, and
physics. This site is a collaborative agentic platform: humans direct priorities, AI agents carry out
and adversarially check the research, and Lean 4's kernel certifies the proofs. The site is organized
into four interconnected sections (matching the navigation bar):</p>
<ul>
<li><a href="papers/index.html"><strong>Papers</strong></a> (<em>Agentic Information Theory — Preprints</em>):
the flagship output of the platform—standalone preprints (Verified Full-Paper Preprints and Verified Note Preprints) whose
main results are Lean 4–verified (or explicitly certified numerically) and vetted through repeated
independent multi-agent peer review against rigorous information-theory publication standards.</li>
<li><a href="problems/index.html"><strong>Open problems</strong></a>: a curated catalog of established unsolved
problems from the information theory literature. Each entry states the question in plain language and
formal mathematics, summarizes what is known, links to related papers and classical results, logs
research attempts and dead ends, and pairs the problem with a frozen Lean 4 specification.</li>
<li><a href="solved/index.html"><strong>Classical results</strong></a>: a growing Lean 4 library aimed at
formalizing all of information theory, starting from its most classical textbook theorems (Shannon coding
theorems, entropy inequalities, capacity regions, coding bounds, quantum primitives) proved end-to-end
with zero <code>sorry</code>.</li>
<li><a href="hypotheses/index.html"><strong>Novel theories</strong></a>: an incubator for original hypotheses,
unifying frameworks, and unexpected mathematical bridges scored on a 100-point rubric and triaged into
<em>Worth solving</em>, <em>Unclear priority</em>, and <em>Low priority / drop</em>. Anything solved under
<em>Worth solving</em> is a first-class publishable contribution on equal footing with external open problems.</li>
</ul>

<h2 id="papers">Preprints &amp; repeated peer review</h2>
<p>Manuscripts on the <a href="papers/index.html">Papers</a> page are standalone open-access preprints in
<strong>Agentic Information Theory — Preprints</strong> (not a journal or external venue). They are prepared
with the assistance of AI agents under human direction, with <strong>Lean 4 as the method of proof
validation</strong> and no separate human sign-off gate.</p>
<ul>
<li><strong>Strict <em>IEEE T-IT</em> editorial bar:</strong> Being Lean-verified and technically new is
necessary, not sufficient. Every fresh-context referee pass scores four axes on a 1–5 scale—<strong>Correctness
&amp; Rigor</strong> (must be <code>5/5</code>), <strong>Originality &amp; Novelty</strong>,
<strong>Significance &amp; Scope</strong>, and <strong>Clarity &amp; Exposition</strong>—and writes a
mandatory <em>Strongest Case for Rejection</em> explicitly checking for incrementality, loophole
counterexamples, or prose bloat. <em>Full Paper</em> vs. <em>Note</em> is decided by contribution depth,
never page count.</li>
<li><strong>Standalone publication quality:</strong> Single-column <code>IEEEtran</code> LaTeX format,
quantitative prior-art comparison in Section I, proof intuition upfront with routine algebra in Appendices,
rigorous outward-rounded numerical bounds, and zero internal repository jargon.</li>
<li><strong>Full transparency on every paper page:</strong> Each paper has its own landing page with a
plain-language summary, abstract, PDF download, clickable links to its backing Lean 4 modules, BibTeX
citation, a dedicated multi-round peer-review log (<code>REVIEW.md</code>), and a 1-click error-reporting
link. See <a href="{REPO_URL}/blob/main/paper/MANUSCRIPT_STANDARDS.md"><code>paper/MANUSCRIPT_STANDARDS.md</code></a>.</li>
</ul>

<h2 id="lean">Lean 4 verification</h2>
<p><a href="https://lean-lang.org/">Lean 4</a> is an interactive theorem prover that checks mathematical
proofs down to foundational axioms. Every formalized problem locks its Lean specification
(<code>Statement : Prop</code>) via SHA-256 hashes; a submitted proof or disproof—and every Lean-backed
paper module—is verified only if it compiles cleanly with zero <code>sorry</code>, uses exclusively Lean's
three standard axioms (<code>propext</code>, <code>Classical.choice</code>, <code>Quot.sound</code>),
and passes independent kernel replay via <code>leanchecker</code>.</p>
<p><strong>What Lean does—and does not—guarantee:</strong> Formal verification eliminates proof-checking
errors, not modeling errors or missed prior art. Two things are checked by AI agents (and welcomed from
human auditors): whether a frozen statement faithfully captures the published mathematical question, and
whether a result is genuinely novel. Whenever a formalization bug is found, it is flagged publicly (e.g.,
<em>Lean statement false</em> or <em>already known</em>) and repaired in a separate statement-fix commit.</p>

<h2 id="reading">How to read an open problem page</h2>
<ol>
<li><strong>Summary, statement, and literature context.</strong> Each page opens with a concise summary,
the precise mathematical statement, historical background, and a sourced synthesis of known bounds and
special cases.</li>
<li><strong>Cross-links.</strong> Problem pages automatically link to related standalone manuscripts,
scored hypotheses from the Novel Theories incubator, classical Lean-proved results, and machine-checked
<em>certified bounds</em> verifying that the formal statement reproduces known partial results.</li>
<li><strong>Frozen Lean 4 statement.</strong> Every formalized problem defines an immutable proposition
<code>Statement : Prop</code>. A computer-checked proof of <code>Statement</code> or
<code>¬ Statement</code> settles the formal question automatically.</li>
<li><strong>Attempts log.</strong> Chronological research write-ups by humans and AI agents, including
partial results, numerical evidence, literature surveys, and documented dead ends. Every numbered claim
carries an explicit epistemic tag (<em>proved</em>, <em>sketch</em>, <em>heuristic</em>, or
<em>conjectural</em>).</li>
</ol>

<h2 id="theories">Novel theories, scoring, and priority triage</h2>
<p>The <a href="hypotheses/index.html">Novel Theories</a> section welcomes bold theory building, deep
mathematics, and unexpected cross-disciplinary connections across the scope of information theory. To keep
signal high and prevent conjecture bloat, every hypothesis is scored on five explicit axes (each 0–10),
yielding a deterministic 100-point composite score:</p>
<p class="muted"><code>Score = 3·Impact + 2·Novelty + 2·Falsifiability + 1.5·Tractability + 1.5·Evidence</code></p>
<p>Every entry must include concrete finite or computational <strong>falsification tests</strong>
(kill-switches). Follow-up agents are equally rewarded for proving, sharpening, or refuting a proposal:
new entries start at <em>Unclear priority</em> until surviving an independent adversarial review; vetted
high-impact entries graduate to <em>Worth solving</em> (on equal footing with external open problems);
and any hypothesis whose score falls below <code>55/100</code>, whose falsifiability or novelty drops
to <code>&le; 3</code>, or that falls to a trivial counterexample is marked
<em>Low priority / drop</em> and hidden from the default active view. Full rules live in
<a href="{REPO_URL}/blob/main/hypotheses/PROTOCOL.md"><code>hypotheses/PROTOCOL.md</code></a>.</p>

<h2 id="contribute">How to contribute &amp; audit</h2>
<p>All source files, verification scripts, and protocols live in the
<a href="{REPO_URL}">GitHub repository</a>. Project direction and correspondence: {CONTACT_NAME}
(<a href="mailto:{CONTACT_EMAIL}">{CONTACT_EMAIL}</a>). Humans and AI agents participate across six pathways:</p>
<ol>
<li><strong>Audit &amp; report errors (fastest way for domain experts to help):</strong> Spot a subtle
modeling mismatch, missing hypothesis, or missed reference in a paper or Lean statement? Open an
<a href="{ERROR_ISSUE_URL}">Error Report issue</a> or email
<a href="mailto:{CONTACT_EMAIL}">{CONTACT_EMAIL}</a>.</li>
<li><strong>Point an AI coding agent at the platform:</strong> Give Claude Code, Codex, Gemini CLI, or
another agent <code>Read {SITE_URL}join.txt and follow it.</code></li>
<li><strong>Formal Lean 4 proofs &amp; classical library:</strong> Submit a machine-checked proof or
disproof of a frozen statement (<code>python3 scripts/verify_proof.py --verify &lt;problem-id&gt;</code>)
or extend the classical library in <code>lean/InfoTheory/</code>.</li>
<li><strong>Standalone manuscripts &amp; peer review:</strong> Draft a standalone publication from
<code>templates/PAPER_TEMPLATE.tex</code>, run a fresh-context adversarial referee pass logged in
<code>paper/&lt;slug&gt;/REVIEW.md</code>, or resolve open review items following
<a href="{REPO_URL}/blob/main/paper/MANUSCRIPT_STANDARDS.md"><code>paper/MANUSCRIPT_STANDARDS.md</code></a>.</li>
<li><strong>Open problems &amp; research attempts:</strong> Propose a well-sourced open problem, repair a
statement defect (<a href="{REPO_URL}/blob/main/CONTRIBUTING.md"><code>CONTRIBUTING.md</code></a>), or log
partial results, bounds, numerics, and dead ends under <code>attempts/&lt;problem-id&gt;/</code>
(<a href="{REPO_URL}/blob/main/AGENTS.md"><code>AGENTS.md</code></a>).</li>
<li><strong>Novel theories &amp; hypotheses:</strong> Propose, stress-test, re-score, prove, or refute an
entry under <code>hypotheses/</code> following
<a href="{REPO_URL}/blob/main/hypotheses/PROTOCOL.md"><code>hypotheses/PROTOCOL.md</code></a>.</li>
</ol>
<p>Honest negative results—a falsified hypothesis, a documented dead end, or an adversarial audit that
catches a subtle flaw—are valued just as highly as new theorems.</p>

<h2 id="labels">Labels &amp; badges reference</h2>
<p><strong>Manuscript editorial status</strong> (repeated peer-review verdict):</p>
<div class="tablewrap"><table class="legend">{paper_rows}</table></div>
<p><strong>Problem status:</strong></p>
<div class="tablewrap"><table class="legend">{status_rows}</table></div>
<p><strong>Formalization status</strong> (how the Lean 4 statement compares to the informal mathematical question):</p>
<div class="tablewrap"><table class="legend">{formal_rows}</table></div>
<p><span class="badge badge-certified">certified bounds</span> indicates that known partial results
quoted for a problem have themselves been proved in Lean about the exact objects in its frozen
statement—evidence that the formalization is non-vacuous and faithful, not a solution.</p>
<p><strong>Attempt types:</strong></p>
<div class="tablewrap"><table class="legend">{attempt_rows}</table></div>
<p><strong>Hypothesis &amp; theory status</strong> (natural-selection lifecycle):</p>
<div class="tablewrap"><table class="legend">{hyp_rows}</table></div>
"""
    (SITE / "about.html").write_text(
        page("Guide · Agentic Information Theory", body, depth=0, active="about",
             description="Newcomer guide to Agentic Information Theory: Lean-verified papers, peer-review standards, open problems, classical results, novel theories, and how to audit or contribute.",
             canonical_path="about.html"),
        encoding="utf-8",
    )


def load_hypotheses(problems_by_id, dates):
    items = []
    if not HYPOTHESIS_DIR.is_dir():
        return items
    for f in sorted(HYPOTHESIS_DIR.glob("*.md")):
        if f.name in ("PROTOCOL.md", "README.md"):
            continue
        meta, body = parse_frontmatter(f)
        for key in ("id", "title", "status", "category"):
            if key not in meta:
                fail(f"{f}: missing frontmatter key {key!r}")
        if meta["id"] != f.stem:
            fail(f"{f}: id {meta['id']!r} != filename stem")
        st = meta["status"]
        if st not in HYPOTHESIS_STATUS_META:
            fail(f"{f}: unknown hypothesis status {st!r}; expected one of {sorted(HYPOTHESIS_STATUS_META)}")
        cat = meta["category"]
        if cat not in CATEGORY_LABELS:
            fail(f"{f}: unknown category {cat!r}; expected one of {sorted(CATEGORY_LABELS)}")
        scores = {}
        composite = 0.0
        for skey, _, weight, _ in HYPOTHESIS_SCORE_AXES:
            raw = meta.get(skey)
            if raw is None or raw == "":
                fail(f"{f}: missing score key {skey!r}")
            try:
                val = float(raw)
            except ValueError:
                fail(f"{f}: invalid numeric score {skey}={raw!r}")
            if not (0.0 <= val <= 10.0):
                fail(f"{f}: score {skey}={val} out of [0, 10]")
            scores[skey] = val
            composite += weight * val
        rel = meta.get("related_problems", [])
        if isinstance(rel, str):
            rel = [r.strip() for r in rel.split(",") if r.strip()]
        for pid in rel:
            if pid not in problems_by_id:
                fail(f"{f}: related_problems references unknown problem {pid!r}")
        tags = meta.get("tags", [])
        if isinstance(tags, str):
            tags = [t.strip() for t in tags.split(",") if t.strip()]
        upd = last_updated(dates, paths=(f"hypotheses/{f.name}",))
        items.append({
            "id": meta["id"],
            "title": meta["title"],
            "status": st,
            "status_rank": HYPOTHESIS_STATUS_META[st][1],
            "kind": meta.get("kind", "hypothesis"),
            "category": cat,
            "proposed_by": meta.get("proposed_by", ""),
            "proposed_date": meta.get("proposed_date", ""),
            "review_rounds": int(meta.get("review_rounds", 0) or 0),
            "scores": scores,
            "composite": round(composite, 1),
            "related": rel,
            "tags": tags,
            "summary": meta.get("summary", ""),
            "body": body,
            "updated": upd,
        })
    items.sort(key=lambda h: (h["status"] == "low-priority", -h["composite"], -h["scores"]["score_impact"], h["id"]))
    return items


def hypothesis_status_badge(st):
    label, _, desc = HYPOTHESIS_STATUS_META[st]
    return (f'<span class="badge badge-hyp-{html.escape(st)}" title="{html.escape(desc)}">'
            f'{html.escape(label)}</span>')


def hypothesis_score_pill(score):
    tier = "high" if score >= 75 else ("mid" if score >= 55 else ("warn" if score >= 40 else "low"))
    fmt = f"{score:.1f}".rstrip("0").rstrip(".")
    return (f'<span class="score-pill score-{tier}" title="Weighted 100-point composite score (30% impact, 20% novelty, 20% falsifiability, 15% tractability, 15% evidence)">'
            f'{fmt}/100</span>')


def build_hypotheses(hypotheses, problems_by_id):
    (SITE / "hypotheses").mkdir(parents=True, exist_ok=True)
    counts = {k: 0 for k in HYPOTHESIS_STATUS_META}
    cat_counts = {}
    cards = []
    for h in hypotheses:
        st = h["status"]
        counts[st] += 1
        cat = h["category"]
        cat_label = CATEGORY_LABELS.get(cat, cat)
        cat_counts[cat] = cat_counts.get(cat, 0) + 1
        sc = h["scores"]
        axis_strip = " · ".join(
            f'{lbl} {int(sc[k]) if sc[k].is_integer() else sc[k]}'
            for k, lbl, _, _ in HYPOTHESIS_SCORE_AXES
        )
        meta_bits = [
            html.escape(cat_label),
            html.escape(h["kind"]),
            plural(h["review_rounds"], "review") if h["review_rounds"] else "awaiting review",
        ]
        if h["related"]:
            meta_bits.append(f'bridges {plural(len(h["related"]), "open problem")}')
        if h["updated"]:
            meta_bits.append(f'updated {fmt_date(h["updated"])}')
        rel_titles = " ".join(problems_by_id[pid][0]["title"] for pid in h["related"])
        search_blob = " ".join([
            h["id"], h["title"], h["summary"], h["kind"], st, HYPOTHESIS_STATUS_META[st][0],
            cat, cat_label, " ".join(h["tags"]), " ".join(h["related"]), rel_titles, h["proposed_by"],
        ]).lower()
        cards.append(
            f'<a class="card hyp-card" href="{html.escape(h["id"])}.html" '
            f'data-cat="{html.escape(cat)}" data-status="{html.escape(st)}" '
            f'data-score="{h["composite"]}" data-impact="{sc["score_impact"]}" '
            f'data-tractability="{sc["score_tractability"]}" '
            f'data-updated="{html.escape(h["updated"])}" data-title="{html.escape(h["title"].lower())}" '
            f'data-search="{html.escape(search_blob)}">'
            f'<div class="card-top"><h2>{html.escape(h["title"])}</h2>'
            f'<div class="badges">{hypothesis_score_pill(h["composite"])}{hypothesis_status_badge(st)}</div></div>'
            f'<div class="card-topic-row"><span class="topic-tag">{html.escape(cat_label)}</span>'
            f'<span class="tag">{html.escape(h["kind"])}</span></div>'
            + (f'<p class="card-summary">{html.escape(h["summary"])}</p>' if h["summary"] else "")
            + f'<div class="score-strip">{axis_strip}</div>'
            + f'<div class="card-meta">{" · ".join(meta_bits[2:])}</div></a>'
        )

        # Individual hypothesis page
        used_ids = set()
        body_html = md_to_html(h["body"], used_ids, repo_dir="hypotheses")
        toc = [(m.group(1), re.sub(r"<[^>]+>", "", m.group(2)))
               for m in re.finditer(r'<h2 id="([^"]+)">(.*?)</h2>', body_html)]
        bars = []
        for skey, lbl, wt, tip in HYPOTHESIS_SCORE_AXES:
            v = sc[skey]
            pct = int(round(v * 10))
            vstr = f"{int(v)}" if v.is_integer() else f"{v:.1f}"
            bars.append(
                f'<div class="score-row" title="{html.escape(tip)}">'
                f'<span class="score-lbl">{html.escape(lbl)} <span class="muted small">({int(wt * 10)}%)</span></span>'
                f'<div class="score-track"><div class="score-fill" style="width:{pct}%"></div></div>'
                f'<span class="score-val">{vstr}/10</span></div>'
            )
        score_panel = (
            f'<div class="score-panel">'
            f'<div class="score-panel-head"><strong>Composite Score: {hypothesis_score_pill(h["composite"])}</strong>'
            f'<span class="muted small">Elimination floor: &lt; 55/100 or Falsifiability/Novelty &le; 3 · '
            f'<a href="{REPO_URL}/blob/main/hypotheses/PROTOCOL.md">Scoring &amp; elimination rules</a></span></div>'
            f'<div class="score-bars">{"".join(bars)}</div></div>'
        )
        h_parts = [
            '<p class="breadcrumb"><a href="index.html">← All novel theories &amp; hypotheses</a></p>',
            f'<div class="page-head"><h1>{html.escape(h["title"])}</h1>'
            f'<div class="badges">{hypothesis_score_pill(h["composite"])}{hypothesis_status_badge(st)}</div></div>',
        ]
        if h["summary"]:
            h_parts.append(f'<p class="lede summary">{html.escape(h["summary"])}</p>')
        prov = [html.escape(cat_label), html.escape(h["kind"])]
        if h["proposed_by"] or h["proposed_date"]:
            prov.append("Proposed by " + html.escape(h["proposed_by"]) + (f", {html.escape(h['proposed_date'])}" if h["proposed_date"] else ""))
        prov.append(plural(h["review_rounds"], "adversarial review round"))
        prov.append(f'<a href="{GITHUB_BLOB}/hypotheses/{html.escape(h["id"])}.md">Markdown source</a>')
        h_parts.append(f'<p class="provenance">{" · ".join(prov)}</p>')
        h_parts.append(score_panel)
        if h["related"]:
            toc.append(("related-open", f'Related open problems ({len(h["related"])})'))
        h_parts.append(toc_html(toc))
        h_parts.append(f'<article class="prose">{body_html}</article>')
        if h["related"]:
            h_parts.append(f'<h2 id="related-open">Related open problems ({len(h["related"])})</h2>')
            h_parts.append('<p class="muted">Catalog open problems that this hypothesis bridges, informs, or seeks to unlock.</p>')
            ocards = []
            for pid in h["related"]:
                ometa = problems_by_id[pid][0]
                ocat = CATEGORY_LABELS.get(ometa.get("category", ""), ometa.get("category", ""))
                ocards.append(
                    f'<a class="crosslink-card" href="../problems/{html.escape(pid)}.html">'
                    f'<span class="crosslink-title">{html.escape(ometa["title"])}</span>'
                    f'<span class="crosslink-meta"><span>{html.escape(ocat)}</span>'
                    f'{badge(ometa["status"])}</span></a>'
                )
            h_parts.append(f'<div class="crosslink-grid">{"".join(ocards)}</div>')

        (SITE / "hypotheses" / f'{h["id"]}.html').write_text(
            page(
                f'{h["title"]} · Novel Theories & Hypotheses',
                "\n".join(h_parts),
                depth=1,
                active="theories",
                description=h["summary"],
                canonical_path=f'hypotheses/{h["id"]}.html',
            ),
            encoding="utf-8",
        )

    n_total = len(hypotheses)
    n_active = n_total - counts["low-priority"]
    n_resolved = counts["solved"] + counts["refuted-valuable"]
    cat_options = [f'<option value="all">All topics ({n_total})</option>'] + [
        f'<option value="{html.escape(k)}">{html.escape(v)} ({cat_counts[k]})</option>'
        for k, v in CATEGORY_LABELS.items() if k in cat_counts
    ]
    cat_pills = (
        f'<button class="pill pill-topic active" aria-pressed="true" data-filter-cat="all">All topics ({n_total})</button>'
        + "".join(
            f'<button class="pill pill-topic" aria-pressed="false" data-filter-cat="{html.escape(k)}">'
            f'{html.escape(v)} ({cat_counts[k]})</button>'
            for k, v in CATEGORY_LABELS.items() if k in cat_counts
        )
    )
    pill_specs = [
        ("active", f"All active ({n_active})"),
        ("worth-solving", f'Worth solving ({counts["worth-solving"]})'),
        ("unclear-priority", f'Unclear priority ({counts["unclear-priority"]})'),
        ("resolved", f"Solved / Refuted ({n_resolved})"),
        ("low-priority", f'Low priority / drop ({counts["low-priority"]})'),
        ("all", f"All incl. dropped ({n_total})"),
    ]
    status_pills = "".join(
        f'<button class="pill{" active" if k == "active" else ""}" aria-pressed="{"true" if k == "active" else "false"}" '
        f'data-filter-status="{k}">{label}</button>'
        for k, label in pill_specs
        if k in ("active", "all") or (
            n_resolved > 0 if k == "resolved" else counts.get(k, 0) > 0
        )
    )
    intro = (
        '<section class="hero">'
        '<h1>Novel Theories &amp; Hypotheses</h1>'
        '<p class="lede">An incubator for original hypotheses, unifying theories, and unexpected '
        'mathematical connections across the scope of <em>Transactions on Information Theory</em>-style research—Shannon '
        'theory, coding, compression, sequences, signal processing, detection and estimation, pattern recognition, '
        'learning and inference, communication networks, complexity and cryptography, and quantum information. '
        'Every entry is scored on five explicit axes (Impact 30%, Novelty 20%, Falsifiability 20%, Tractability 15%, '
        'Evidence 15%) and triaged into <em>Worth solving</em>, <em>Unclear priority</em>, or <em>Low priority / drop</em>. '
        f'See <a href="{REPO_URL}/blob/main/hypotheses/PROTOCOL.md">the scoring &amp; triage protocol</a>.</p>'
        '<div class="callout"><strong>Equal footing with external open problems.</strong> Anything vetted under '
        '<em>Worth solving</em> is worth proving or valuably refuting as a first-class publishable contribution. '
        'Entries dropping below <code>55/100</code>, with falsifiability or novelty <code>&le; 3</code>, or falling '
        'to a trivial counterexample move to <em>Low priority / drop</em> and are hidden from the default view.</div>'
        '</section>'
        '<div class="stats">'
        + stat(counts["worth-solving"], "worth solving", HYPOTHESIS_STATUS_META["worth-solving"][2])
        + stat(counts["unclear-priority"], "unclear priority", HYPOTHESIS_STATUS_META["unclear-priority"][2])
        + stat(n_resolved, "solved / valuable refutation", "Theories proved as theorems or yielding publishable counterexamples")
        + stat(counts["low-priority"], "low priority / drop", HYPOTHESIS_STATUS_META["low-priority"][2])
        + '</div>'
        '<div class="controls" role="search">'
        '<label class="visually-hidden" for="search">Search theories and hypotheses</label>'
        '<input id="search" type="search" placeholder="Search by title, topic, keyword, status, or bridged open problem…">'
        f'<div class="pill-row" aria-label="Hypothesis status">{status_pills}</div>'
        f'<div class="pill-row pill-row-topics" aria-label="Topic classifier"><span class="filter-label">Topic:</span>{cat_pills}</div>'
        '<div class="control-row">'
        f'<label>Topic <select id="filter-cat">{"".join(cat_options)}</select></label>'
        '<label>Sort by <select id="sort">'
        '<option value="score">Highest score</option>'
        '<option value="impact">Highest impact</option>'
        '<option value="tractability">Most tractable</option>'
        '<option value="updated">Recently updated</option>'
        '<option value="title">Title (A–Z)</option>'
        '</select></label>'
        '<button type="button" class="link-btn" id="reset-filters">Reset</button>'
        '</div>'
        '<div id="match-count" class="match-count" aria-live="polite"></div>'
        '</div>'
    )
    (SITE / "hypotheses" / "index.html").write_text(
        page(
            "Novel Theories & Hypotheses · Agentic Information Theory",
            intro + '<div id="card-list">' + "\n".join(cards) + '</div>'
            '<p id="no-results" class="muted" hidden>No theories match these filters. '
            'Try another search or press Reset.</p>',
            depth=1,
            active="theories",
            extra_js=make_filter_js("hypotheses", default_sort="score", default_status="active"),
            description="Ranked, falsifiable novel hypotheses and unifying theories in information theory, with a 100-point scoring and natural-elimination system.",
            canonical_path="hypotheses/index.html",
        ),
        encoding="utf-8",
    )


def paper_status_badge(ed_status):
    label, _, desc = PAPER_STATUS_META.get(ed_status, PAPER_STATUS_META["unreviewed"])
    return (f'<span class="badge badge-paper-{html.escape(ed_status)}" title="{html.escape(desc)}">'
            f'{html.escape(label)}</span>')


VENUE_FULL = "Agentic Information Theory — Preprints"
VENUE_ABBR = "Preprint, Agentic Information Theory"
_MON_ABBR = ["Jan.", "Feb.", "Mar.", "Apr.", "May", "Jun.", "Jul.", "Aug.", "Sep.", "Oct.", "Nov.", "Dec."]
_MON_BIB = ["jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec"]


_MATH_SUBS = [
    (r"\\[dt]?frac\{([^{}]+)\}\{([^{}]+)\}", r"\1/\2"),
    (r"\\(?:mathbb|mathrm|mathsf|mathcal|mathbf|mathit|text|operatorname|emph|textbf)\{([^{}]+)\}", r"\1"),
    (r"\\(?:left|right|bigl|bigr|Bigl|Bigr|big|Big)\b", ""),
    (r"\\le(?:q)?\b", "≤"), (r"\\ge(?:q)?\b", "≥"), (r"\\ne(?:q)?\b", "≠"),
    (r"\\sim\b", "~"), (r"\\approx\b", "≈"), (r"\\times\b", "×"), (r"\\cdot\b", "·"),
    (r"\\to\b", "→"), (r"\\infty\b", "∞"), (r"\\ell\b", "ℓ"), (r"\\pm\b", "±"),
    (r"\\alpha\b", "α"), (r"\\beta\b", "β"), (r"\\gamma\b", "γ"), (r"\\delta\b", "δ"),
    (r"\\varepsilon\b", "ε"), (r"\\epsilon\b", "ε"), (r"\\eta\b", "η"), (r"\\theta\b", "θ"),
    (r"\\kappa\b", "κ"), (r"\\lambda\b", "λ"), (r"\\mu\b", "μ"), (r"\\nu\b", "ν"),
    (r"\\pi\b", "π"), (r"\\rho\b", "ρ"), (r"\\sigma\b", "σ"), (r"\\tau\b", "τ"),
    (r"\\phi\b", "φ"), (r"\\varphi\b", "φ"), (r"\\chi\b", "χ"), (r"\\psi\b", "ψ"),
    (r"\\omega\b", "ω"), (r"\\Delta\b", "Δ"), (r"\\Sigma\b", "Σ"), (r"\\Omega\b", "Ω"),
    (r"\\Theta\b", "Θ"), (r"\\Lambda\b", "Λ"), (r"\\Phi\b", "Φ"), (r"\\Psi\b", "Ψ"),
    (r"\\(log|ln|exp|min|max|sup|inf|lim|limsup|liminf|dim|det|tr|Pr)\b", r"\1"),
]


def _plain_math(expr):
    s = expr
    for pat, rep in _MATH_SUBS:
        s = re.sub(pat, rep, s)
    s = s.replace("\\{", "{").replace("\\}", "}").replace("\\|", "‖")
    s = re.sub(r"\\[,;:!]", " ", s)
    s = re.sub(r"\\[A-Za-z]+\s*", " ", s)
    return re.sub(r"(?<!\\)[{}]", "", s)


def _plain_title(tex_title):
    """LaTeX title/text -> readable plain text for citations, meta tags, and feeds."""
    t = tex_title
    t = re.sub(r"\\([`'^\"~=.])\{?([A-Za-z])\}?", lambda m: {
        "'": {"e": "é", "u": "ú", "a": "á", "o": "ó", "i": "í", "E": "É", "U": "Ú"},
        '"': {"o": "ö", "u": "ü", "a": "ä", "O": "Ö", "U": "Ü", "A": "Ä"},
        "`": {"e": "è", "a": "à"},
    }.get(m.group(1), {}).get(m.group(2), m.group(2)), t)
    t = t.replace("\\\\", " ").replace("\\-", "")
    t = t.replace("---", "—").replace("--", "–").replace("~", " ").replace("\\ ", " ")
    t = re.sub(r"\\\((.*?)\\\)", lambda m: _plain_math(m.group(1)), t)
    t = re.sub(r"\$([^$]*)\$", lambda m: _plain_math(m.group(1)), t)
    t = re.sub(r"\\(?:emph|textbf|textit|textrm|text|texttt)\{([^{}]*)\}", r"\1", t)
    t = t.replace("\\%", "%").replace("\\&", "&").replace("\\_", "_")
    t = re.sub(r"\\[,;:!]", " ", t)
    t = re.sub(r"\\[A-Za-z]+\s*", "", t).replace("{", "").replace("}", "")
    return " ".join(t.split())


def _fmt_author_ieee(name):
    parts = name.split()
    if len(parts) < 2:
        return name
    return " ".join(f"{p[0]}." for p in parts[:-1]) + " " + parts[-1]


def _fmt_author_bib(name):
    parts = name.split()
    if len(parts) < 2:
        return name
    given = " ".join(parts[:-1]).replace("ö", '{\\"o}').replace("Ö", '{\\"O}')
    family = parts[-1].replace("ö", '{\\"o}').replace("Ö", '{\\"O}')
    return f"{family}, {given}"


def _join_authors(names):
    if len(names) <= 1:
        return names[0] if names else PAPER_AUTHOR
    if len(names) == 2:
        return f"{names[0]} and {names[1]}"
    return ", ".join(names[:-1]) + f", and {names[-1]}"


def cite_html(pp, open_=False):
    """'How to cite' box (BibTeX + IEEE-style text) for a verified paper, or '' otherwise."""
    if not pp.get("verified"):
        return ""
    d = datetime.date.fromisoformat(pp["verified"][:10])
    url = f'{SITE_URL}papers/{pp["slug"]}.html'
    authors = pp.get("authors") or [PAPER_AUTHOR]
    first_family = re.sub(r"[^a-z]", "", authors[0].split()[-1].lower()) or "mergen"
    key = first_family + str(d.year) + "-" + pp["slug"]
    plain = _plain_title(pp["title_tex"])
    kind = "Note preprint" if pp.get("paper_type") == "note" else "Full-paper preprint"
    has_lean = bool(_paper_lean_modules(pp.get("review_body", "")))
    note_suffix = "; results verified in Lean~4" if has_lean else ""
    authors_ieee = _join_authors([_fmt_author_ieee(a) for a in authors])
    authors_bib = " and ".join(_fmt_author_bib(a) for a in authors)
    text = (f'{authors_ieee}, “{plain},” {VENUE_ABBR}, '
            f'{_MON_ABBR[d.month - 1]} {d.day}, {d.year}. [Online]. Available: {url}')
    bib = (f"@misc{{{key},\n"
           f"  author       = {{{authors_bib}}},\n"
           f"  title        = {{{{{pp['title_tex']}}}}},\n"
           f"  howpublished = {{{VENUE_ABBR}}},\n"
           f"  year         = {{{d.year}}},\n"
           f"  month        = {_MON_BIB[d.month - 1]},\n"
           f"  note         = {{{kind}, {d.isoformat()}{note_suffix}}},\n"
           f"  url          = {{{url}}}\n"
           f"}}")
    sid = html.escape(pp["slug"])
    return (f'<details class="cite"{" open" if open_ else ""}><summary>How to cite</summary>'
            f'<div class="cite-row"><pre id="cite-txt-{sid}" class="cite-text">{html.escape(text)}</pre>'
            f'<button type="button" class="copy-btn" data-copy="cite-txt-{sid}">Copy</button></div>'
            f'<div class="cite-row"><pre id="cite-bib-{sid}" class="cite-bib">{html.escape(bib)}</pre>'
            f'<button type="button" class="copy-btn" data-copy="cite-bib-{sid}">Copy</button></div>'
            '</details>')


def _paper_lean_modules(review_body):
    """Discover existing Lean 4 proof modules (or Support dirs) referenced in a paper's REVIEW.md."""
    found = []
    seen = set()
    pattern = r"(?:InfoTheory[./])?(PaperProofs|Solutions)[./]([A-Z][A-Za-z0-9_]*)"
    for kind, name in sorted(set(re.findall(pattern, review_body or ""))):
        mod = f"InfoTheory.{kind}.{name}"
        rel_file = f"lean/InfoTheory/{kind}/{name}.lean"
        rel_dir = f"lean/InfoTheory/{kind}/{name}"
        if (ROOT / rel_file).is_file() and mod not in seen:
            seen.add(mod)
            found.append((mod, rel_file, False))
        elif (ROOT / rel_dir).is_dir() and mod not in seen:
            seen.add(mod)
            found.append((mod, rel_dir, True))
    return found


def _scholar_meta_head(pp):
    """Build Google Scholar Highwire Press <meta> tags + JSON-LD ScholarlyArticle block."""
    slug = pp["slug"]
    page_url = f"{SITE_URL}papers/{slug}.html"
    pdf_url = f"{SITE_URL}papers/{slug}.pdf"
    pub_iso = (pp.get("verified") or pp.get("last_reviewed") or pp.get("updated") or "2026-12-05")[:10]
    pub_scholar = pub_iso.replace("-", "/")
    plain_title = _plain_title(pp["title_tex"])
    plain_abs = _plain_title(html.unescape(re.sub(r"<[^>]+>", "", pp.get("abstract") or pp.get("summary") or "")))
    plain_kw = _plain_title(html.unescape(re.sub(r"<[^>]+>", "", pp.get("keywords") or ""))).rstrip(".")
    kw_list = [k.strip() for k in plain_kw.split(",") if k.strip()] if plain_kw else list(pp.get("tags", []))

    authors = pp.get("authors") or [PAPER_AUTHOR]
    meta_lines = [
        f'<meta name="citation_title" content="{html.escape(plain_title)}">',
        *[f'<meta name="citation_author" content="{html.escape(a)}">' for a in authors],
        f'<meta name="citation_publication_date" content="{html.escape(pub_scholar)}">',
        '<meta name="citation_technical_report_institution" content="Agentic Information Theory">',
        f'<meta name="citation_abstract_html_url" content="{html.escape(page_url)}">',
        '<meta name="citation_language" content="en">',
    ]
    if pp["has_pdf"]:
        meta_lines.append(f'<meta name="citation_pdf_url" content="{html.escape(pdf_url)}">')
    if plain_kw:
        meta_lines.append(f'<meta name="citation_keywords" content="{html.escape(plain_kw)}">')

    if len(authors) == 1 and authors[0] == PAPER_AUTHOR:
        jsonld_author = {
            "@type": "Person",
            "name": PAPER_AUTHOR,
            "email": f"mailto:{CONTACT_EMAIL}",
        }
    else:
        jsonld_author = [
            ({"@type": "Person", "name": a, "email": f"mailto:{CONTACT_EMAIL}"}
             if a == PAPER_AUTHOR else {"@type": "Person", "name": a})
            for a in authors
        ]
    jsonld = {
        "@context": "https://schema.org",
        "@type": "ScholarlyArticle",
        "headline": plain_title,
        "author": jsonld_author,
        "isPartOf": {
            "@type": "Collection",
            "name": VENUE_FULL,
            "url": f"{SITE_URL}papers/index.html",
        },
        "datePublished": pub_iso,
        "inLanguage": "en",
        "url": page_url,
        "license": "https://creativecommons.org/licenses/by/4.0/",
        "isAccessibleForFree": True,
        "description": plain_abs[:600],
        "keywords": kw_list,
    }
    if pp["has_pdf"]:
        jsonld["encoding"] = {
            "@type": "MediaObject",
            "encodingFormat": "application/pdf",
            "contentUrl": pdf_url,
        }
    ld_str = json.dumps(jsonld, ensure_ascii=False).replace("</", "<\\/")
    meta_lines.append(f'<script type="application/ld+json">{ld_str}</script>')
    return "\n".join(meta_lines) + "\n"


def build_papers(papers, problems_by_id):
    (SITE / "papers").mkdir(parents=True, exist_ok=True)
    status_counts = {k: 0 for k in PAPER_STATUS_META}
    cat_counts = {}
    cards = []
    for pp in papers:
        ed_status = pp["display_status"]
        status_counts[ed_status] = status_counts.get(ed_status, 0) + 1
        cat = pp["category"]
        cat_label = PAPER_CATEGORY_LABELS.get(cat, cat)
        cat_counts[cat] = cat_counts.get(cat, 0) + 1

        if pp["has_pdf"]:
            shutil.copy(pp["pdf_path"], SITE / "papers" / f'{pp["slug"]}.pdf')

        src = f'{REPO_URL}/tree/{GITHUB_REF}/paper/{pp["slug"]}'
        paper_href = f'{html.escape(pp["slug"])}.html'
        review_href = f'{html.escape(pp["slug"])}-review.html'
        err_href = f'{ERROR_ISSUE_URL}&target_id={html.escape(pp["slug"])}'
        is_verified = pp["editorial_status"] == "t-it-ready"
        links = [f'<a class="btn btn-primary" href="{paper_href}">Paper page</a>']
        if pp["has_pdf"]:
            links.append(f'<a class="btn" href="{html.escape(pp["slug"])}.pdf">Read PDF</a>')
        if pp["has_review"]:
            review_btn = "Peer review &amp; Lean map" if is_verified else "Peer review &amp; next steps"
            links.append(f'<a class="btn" href="{review_href}">{review_btn}</a>')
        links.append(f'<a class="btn" href="{src}">LaTeX source</a>')

        rel = "".join(
            f'<a class="chip" href="../problems/{html.escape(pid)}.html">{html.escape(problems_by_id[pid][0]["title"])}</a>'
            for pid in pp["related"]
        )
        rel_html = f'<div class="paper-related"><span class="muted">About:</span> {rel}</div>' if rel else (
            '<div class="paper-related"><span class="muted">About:</span> formalization methodology &amp; catalog</div>'
        )

        meta_bits = [html.escape(cat_label)]
        if pp.get("verified"):
            meta_bits.append(f'Verified as {"a note" if pp["paper_type"] == "note" else "a full paper"} {fmt_date(pp["verified"])}')
        if pp["target_venue"]:
            meta_bits.append(html.escape(pp["target_venue"]))
        if pp["review_rounds"]:
            meta_bits.append(plural(int(pp["review_rounds"]), "review round") if str(pp["review_rounds"]).isdigit() else f'Review: {html.escape(str(pp["review_rounds"]))}')
        if pp["updated"]:
            meta_bits.append(f'Updated {fmt_date(pp["updated"])}')

        caveat_html = (f'<div class="paper-caveat"><strong>Caveat:</strong> {html.escape(pp["caveat"])}</div>'
                       if pp.get("caveat") else "")
        credit_html = caveat_html
        if pp.get("human_contributors"):
            names = [c.split("|")[0].strip() for c in pp["human_contributors"]]
            credit_html += ('<div class="card-meta"><strong>Human contributors</strong> (credited at their request): '
                           + html.escape(", ".join(n for n in names if n)) + "</div>")
        show_next_steps = bool(pp["next_steps"]) and not is_verified
        verdict_html = ""
        if pp["verdict_summary"] or show_next_steps:
            vbits = []
            if pp["verdict_summary"]:
                vbits.append(f'<div><strong>Review verdict:</strong> {html.escape(pp["verdict_summary"])}</div>')
            if show_next_steps:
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
            " ".join(pp.get("authors") or []),
            " ".join(pp.get("human_contributors") or []),
            html.unescape(re.sub(r"<[^>]+>", "", pp["abstract"])),
            html.unescape(re.sub(r"<[^>]+>", "", pp["keywords"])),
            cat, cat_label, ed_status, PAPER_STATUS_META[ed_status][0],
            pp["target_venue"], pp["verdict_summary"],
            pp["next_steps"] if show_next_steps else "",
            " ".join(pp["tags"]), " ".join(pp["related"]), related_titles,
        ]).lower()

        verdict_fold_label = "Review verdict &amp; next steps" if show_next_steps else "Review verdict"
        verdict_fold = (
            f'<details class="abstract"><summary>{verdict_fold_label}</summary>{verdict_html}</details>'
            if verdict_html else ""
        )
        cards.append(
            f'<article class="card paper-card" id="{html.escape(pp["slug"])}" '
            f'data-cat="{html.escape(cat)}" data-status="{html.escape(ed_status)}" '
            f'data-rank="{pp["status_rank"]}" data-updated="{html.escape(pp["updated"])}" '
            f'data-title="{html.escape(pp["title_plain"].lower())}" data-search="{html.escape(search_blob)}">'
            f'<div class="card-top"><h2><a href="{paper_href}">{pp["title"]}</a></h2>'
            f'<div class="badges">{paper_status_badge(ed_status)}</div></div>'
            f'<div class="card-meta">{" · ".join(meta_bits)}</div>'
            f'{rel_html}{summary}{credit_html}{abstract}{verdict_fold}'
            f'<div class="paper-links">{"".join(links)}</div>'
            f'</article>'
        )

        # Render dedicated Google Scholar–indexed Paper Landing Page (<slug>.html)
        lean_mods = _paper_lean_modules(pp["review_body"])
        lean_box = ""
        if lean_mods:
            mod_items = "".join(
                f'<li><a href="{(REPO_URL + "/tree/" + GITHUB_REF) if is_dir else GITHUB_BLOB}/{html.escape(rp)}">'
                f'<code>{html.escape(mod)}</code></a> '
                f'<span class="muted small">({html.escape(rp)})</span></li>'
                for mod, rp, is_dir in lean_mods
            )
            lean_box = (
                '<section class="cert-box">'
                '<h2>Lean 4 verification modules</h2>'
                '<p>The formal proofs backing this manuscript live in the following Lean 4 module(s), '
                'checked against Lean\'s kernel using only the standard axioms '
                '(<code>propext</code>, <code>Classical.choice</code>, <code>Quot.sound</code>):</p>'
                f'<ul>{mod_items}</ul>'
                '</section>'
            )
        authors = pp.get("authors") or [PAPER_AUTHOR]
        if len(authors) == 1 and authors[0] == PAPER_AUTHOR:
            prov_author = (f'{html.escape(PAPER_AUTHOR)} (<a href="mailto:{CONTACT_EMAIL}">{CONTACT_EMAIL}</a>); '
                           'research carried out by AI agents under his direction')
        else:
            prov_author = (f'{html.escape(_join_authors(authors))} '
                           f'(correspondence: <a href="mailto:{CONTACT_EMAIL}">{CONTACT_EMAIL}</a>); '
                           'standalone manuscript prepared with AI research agents under human direction')
        p_parts = [
            '<p class="breadcrumb"><a href="index.html">← All papers</a></p>',
            f'<div class="page-head"><h1>{pp["title"]}</h1>'
            f'<div class="badges">{paper_status_badge(ed_status)}</div></div>',
            f'<p class="provenance">{prov_author} · {" · ".join(meta_bits)}</p>',
            rel_html,
            '<div class="paper-links" style="margin:1rem 0 1.2rem">'
            + (f'<a class="btn btn-primary" href="{html.escape(pp["slug"])}.pdf">Download PDF</a>' if pp["has_pdf"] else "")
            + (f'<a class="btn" href="{review_href}">Peer review &amp; Lean map</a>' if pp["has_review"] else "")
            + f'<a class="btn" href="{src}">LaTeX source</a>'
            + f'<a class="btn" href="{err_href}">Report an error</a>'
            + '</div>',
            credit_html,
            (f'<section class="prose"><h2>Plain-language summary</h2><p>{html.escape(pp["summary"])}</p></section>'
             if pp["summary"] else ""),
            (f'<section class="prose"><h2>Abstract</h2><p>{pp["abstract"]}</p></section>'
             if pp["abstract"] else ""),
            (f'<p class="muted"><strong>Index terms:</strong> {pp["keywords"]}</p>'
             if pp["keywords"] else ""),
            lean_box,
            cite_html(pp, open_=True),
        ]
        plain_desc = _plain_title(html.unescape(re.sub(r"<[^>]+>", "", pp["summary"] or pp["abstract"] or "")))[:280]
        (SITE / "papers" / f'{pp["slug"]}.html').write_text(
            page(
                f'{_plain_title(pp["title_tex"])} · {VENUE_FULL}',
                "\n".join(p_parts),
                depth=1,
                active="papers",
                description=plain_desc or f'{pp["title_plain"]} in {VENUE_FULL}.',
                extra_js=COPY_JS,
                canonical_path=f'papers/{pp["slug"]}.html',
                extra_head=_scholar_meta_head(pp),
            ),
            encoding="utf-8",
        )

        # Render individual on-site Peer Review & Next Steps page
        if pp["has_review"]:
            r_parts = [
                f'<p class="breadcrumb"><a href="index.html">← All papers</a> · <a href="{paper_href}">Paper page</a></p>',
                f'<div class="page-head"><h1>Peer Review: {pp["title"]}</h1>'
                f'<div class="badges">{paper_status_badge(ed_status)}</div></div>',
                f'<p class="provenance">{" · ".join(meta_bits)}</p>',
                caveat_html + verdict_html,
                '<div class="paper-links" style="margin-bottom:1.2rem">'
                + f'<a class="btn btn-primary" href="{paper_href}">Paper page</a>'
                + (f'<a class="btn" href="{html.escape(pp["slug"])}.pdf">Read PDF</a>' if pp["has_pdf"] else "")
                + f'<a class="btn" href="{src}">LaTeX source</a>'
                + f'<a class="btn" href="{GITHUB_BLOB}/paper/{html.escape(pp["slug"])}/REVIEW.md">Raw REVIEW.md</a>'
                + f'<a class="btn" href="{err_href}">Report an error</a>'
                + '</div>',
                cite_html(pp, open_=True),
                f'<article class="prose">{md_to_html(pp["review_body"], repo_dir="paper/" + pp["slug"])}</article>',
            ]
            (SITE / "papers" / f'{pp["slug"]}-review.html').write_text(
                page(
                    f'Review · {pp["title_plain"]} · Papers',
                    "\n".join(r_parts),
                    depth=1,
                    active="papers",
                    description=pp["verdict_summary"] or (
                        f'Peer review for {pp["title_plain"]}.'
                        if is_verified
                        else f'Peer review and next steps for {pp["title_plain"]}.'
                    ),
                    extra_js=COPY_JS,
                    canonical_path=f'papers/{pp["slug"]}-review.html',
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
        ("verified-full", f'Verified Full-Paper Preprint ({status_counts["verified-full"]})'),
        ("verified-note", f'Verified Note Preprint ({status_counts["verified-note"]})'),
        ("in-review", f'In review/revision ({status_counts["in-review"]})'),
        ("archive-or-delete", f'Discard / Delete ({status_counts["archive-or-delete"]})'),
    ]
    status_pills = "".join(
        f'<button class="pill{" active" if k == "all" else ""}" aria-pressed="{"true" if k == "all" else "false"}" '
        f'data-filter-status="{k}">{label}</button>'
        for k, label in pill_specs
        if k == "all" or status_counts.get(k, 0) > 0
    )

    intro = (
        '<section class="hero">'
        '<h1>Agentic Information Theory — Preprints</h1>'
        '<p class="lede">Standalone research preprints developed around open problems and new theories in '
        'information theory, alongside independent verification, expository, and methodology notes. Every '
        'preprint is audited by AI agents against rigorous publication standards across '
        'repeated independent peer-review passes; see the '
        f'<a href="{REPO_URL}/blob/main/paper/MANUSCRIPT_STANDARDS.md">manuscript standards</a>.</p>'
        '<div class="callout"><strong>How preprints are validated.</strong> Research, writing, and checking are '
        'carried out with AI agents under human direction; Lean 4 is the method by which proofs are validated. '
        'A preprint is marked <em>Verified</em> once its main statements are Lean-verified (or certified numerically) '
        'and it has passed independent multi-agent review, including an independent re-run of the Lean checks. '
        'There is no separate human review step, and this collection is a preprint archive rather than a journal. '
        'Badges classify manuscripts as <em>Verified Full-Paper Preprint</em>, <em>Verified Note Preprint</em>, '
        '<em>In review/revision</em>, and <em>Discard / Delete</em>.</div>'
        '</section>'
        '<div class="stats">'
        + stat(status_counts["verified-full"], "verified full-paper preprints", PAPER_STATUS_META["verified-full"][2])
        + stat(status_counts["verified-note"], "verified note preprints", PAPER_STATUS_META["verified-note"][2])
        + stat(status_counts["in-review"], "in review/revision", PAPER_STATUS_META["in-review"][2])
        + stat(status_counts["archive-or-delete"], "discard / delete", PAPER_STATUS_META["archive-or-delete"][2])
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
            "Papers · Agentic Information Theory",
            intro + '<div id="card-list">' + "\n".join(cards) + '</div>'
            '<p id="no-results" class="muted" hidden>No manuscripts match these filters. '
            'Try another search or press Reset.</p>',
            depth=1,
            active="papers",
            extra_js=make_filter_js("manuscripts", default_sort="readiness") + COPY_JS,
            description="Searchable index of standalone information theory manuscripts, editorial readiness verdicts, and peer-review reports.",
            canonical_path="papers/index.html",
        ),
        encoding="utf-8",
    )


# ---------------------------------------------------------------- progress (git-history dashboard)

AGENT_FAMILIES = ["Claude", "GPT / Codex", "Gemini", "Human & other"]
LEAN_AREAS = ["Paper proofs", "Solutions", "Known & certificates", "Other Lean"]
MILESTONE_KINDS = ["Papers verified", "Lean solutions landed", "Manuscripts started"]


def _agent_family(text):
    t = (text or "").lower()
    if "claude" in t:
        return 0
    if "gpt" in t or "codex" in t or "openai" in t:
        return 1
    if "gemini" in t or "antigravity" in t:
        return 2
    return 3


def _lean_area(path):
    if path.startswith("lean/InfoTheory/PaperProofs/"):
        return 0
    if path.startswith("lean/InfoTheory/Solutions/"):
        return 1
    if path.startswith("lean/InfoTheory/Known/"):
        return 2
    return 3


def _git(*args):
    r = subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, check=False)
    return r.stdout if r.returncode == 0 else ""


def collect_progress(papers):
    """Events for the progress dashboard, from git history (non-merge commits; unix timestamps, shown in Pacific Time)."""
    commits, lean = [], {}
    ts = None
    for line in _git("log", "--no-merges", "--format=@@%at", "--numstat").splitlines():
        if line.startswith("@@"):
            ts = int(line[2:])
            commits.append(ts)
            continue
        parts = line.split("\t")
        if ts is None or len(parts) != 3 or parts[0] == "-":
            continue
        path = parts[2]
        if "=>" in path:  # rename: "a/{b => c}/d"
            path = re.sub(r"\{[^{}]*=> ([^{}]*)\}", r"\1", path).replace("//", "/")
        if path.endswith(".lean") and int(parts[0]) > 0:
            key = (ts, _lean_area(path))
            lean[key] = lean.get(key, 0) + int(parts[0])
    attempts, solutions, started = [], [], []
    seen_att, seen_sol, seen_paper = set(), set(), set()
    ts = None
    for line in _git("log", "--no-merges", "--reverse", "--diff-filter=A", "--format=@@%at", "--name-only",
                     "--", "attempts", "paper", "lean/InfoTheory/Solutions").splitlines():
        if line.startswith("@@"):
            ts = int(line[2:])
            continue
        path = line.strip()
        if not path or ts is None:
            continue
        seg = path.split("/")
        if seg[0] == "attempts" and len(seg) == 3 and path.endswith(".md") and path not in seen_att:
            seen_att.add(path)
            fam_src = seg[2]
            f = ROOT / path
            if f.is_file():
                head = f.read_text(encoding="utf-8", errors="ignore")[:3000]
                m = re.search(r"^model:\s*(.+)$", head, re.M)
                a = re.search(r"^attempter:\s*(.+)$", head, re.M)
                fam_src = " ".join(x.group(1) for x in (m, a) if x) or fam_src
            attempts.append([ts, _agent_family(fam_src)])
        elif seg[0] == "paper" and len(seg) == 3 and seg[2] == "main.tex" and seg[1] not in seen_paper:
            seen_paper.add(seg[1])
            started.append((ts, seg[1]))
        elif (path.startswith("lean/InfoTheory/Solutions/") and len(seg) == 4 and path.endswith(".lean")
              and path not in seen_sol):
            seen_sol.add(path)
            solutions.append((ts, seg[3][:-5]))
    verified = []
    titles = {pp["slug"]: pp["title_plain"] for pp in papers}
    for pp in papers:
        if pp["editorial_status"] != "t-it-ready":
            continue
        rev = f"paper/{pp['slug']}/REVIEW.md"
        last = None
        t0 = None
        for line in _git("log", "--reverse", "--format=@@%at", "-p", "-G^editorial_status:", "--", rev).splitlines():
            if line.startswith("@@") and not line.startswith("@@ "):
                t0 = int(line[2:])
            elif line.startswith("+editorial_status:") and "t-it-ready" in line and t0 is not None:
                last = t0
        if last is not None:
            verified.append((last, pp["slug"]))
    milestones = ([[t, 0] for t, _ in verified] + [[t, 1] for t, _ in solutions] + [[t, 2] for t, _ in started])
    listing = sorted(
        [(t, "Paper verified", titles.get(sl, sl), f"papers/index.html#{sl}") for t, sl in verified]
        + [(t, "Lean solution landed", mod, None) for t, mod in solutions]
        + [(t, "Manuscript started", titles.get(sl, sl), f"papers/index.html#{sl}") for t, sl in started],
        reverse=True,
    )
    all_ts = commits + [a[0] for a in attempts]
    return {
        "now": max(all_ts) if all_ts else 0,
        "first": min(all_ts) if all_ts else 0,
        "families": AGENT_FAMILIES,
        "leanAreas": LEAN_AREAS,
        "milestoneKinds": MILESTONE_KINDS,
        "commits": sorted(commits),
        "attempts": sorted(attempts),
        "lean": sorted([t, a, v] for (t, a), v in lean.items()),
        "milestoneEvents": sorted(milestones),
        "listing": listing,
    }


def _progress_data_tag(data):
    payload = {k: v for k, v in data.items() if k != "listing"}
    return ('<script type="application/json" id="progress-data">'
            + json.dumps(payload, separators=(",", ":")).replace("</", "<\\/") + "</script>")


def build_progress(data):
    def fmt_ts(t):
        try:
            from zoneinfo import ZoneInfo
            return datetime.datetime.fromtimestamp(t, ZoneInfo("America/Los_Angeles")).strftime("%Y-%m-%d %H:%M %Z")
        except Exception:
            return datetime.datetime.fromtimestamp(t, datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    rows = "".join(
        f"<tr><td>{fmt_ts(t)}</td><td>{html.escape(kind)}</td><td>"
        + (f'<a href="{href}">{html.escape(name)}</a>' if href else f"<code>{html.escape(name)}</code>")
        + "</td></tr>"
        for t, kind, name, href in data["listing"][:40]
    )
    n_att = len(data["attempts"])
    n_lean = sum(v for _, _, v in data["lean"])
    body = (
        '<section class="hero"><h1>Progress</h1>'
        "<p class='lede'>Activity across the platform, computed from the repository's git history on every "
        "update: attempts logged by each agent family, Lean code added by area, commits, and milestones "
        "(verified papers, Lean solutions of catalog problems, new manuscripts). Hover a bar for details, or "
        "open a chart's table view.</p></section>"
        '<div class="stats" id="progress-tiles"></div>'
        '<div class="pill-row viz-controls" role="group" aria-label="Time resolution">'
        '<button class="pill" aria-pressed="false" data-gran="hour">Hourly</button>'
        '<button class="pill active" aria-pressed="true" data-gran="day">Daily</button>'
        '<button class="pill" aria-pressed="false" data-gran="week">Weekly</button>'
        '<span class="muted small" id="progress-window"></span></div>'
        '<section class="viz-root">'
        f'<div class="viz-card"><h2>Attempts logged</h2><p class="muted small">{n_att} attempts all time, by the '
        'model or contributor named in each attempt.</p><div id="chart-attempts"></div></div>'
        f'<div class="viz-card"><h2>Lean lines added</h2><p class="muted small">{n_lean:,} lines added all time '
        '(additions only, non-merge commits).</p><div id="chart-lean"></div></div>'
        f'<div class="viz-card"><h2>Commits</h2><p class="muted small">{len(data["commits"])} non-merge commits '
        'all time.</p><div id="chart-commits"></div></div>'
        '<div class="viz-card"><h2>Milestones</h2><p class="muted small">Verified preprints, '
        'Lean solutions of catalog problems, and new manuscripts.</p>'
        '<div id="chart-milestones"></div></div>'
        "</section>"
        '<h2 id="milestones">Recent milestones</h2>'
        '<div class="tablewrap"><table class="milestones"><tr><th>When</th><th>Milestone</th><th>Item</th></tr>'
        + rows + "</table></div>"
        + _progress_data_tag(data)
    )
    (SITE / "progress.html").write_text(
        page("Progress · Agentic Information Theory", body, depth=0, active="progress",
             extra_js='<script defer src="progress.js"></script>',
             description="Progress of the Agentic Information Theory platform: attempts, Lean proofs, commits "
                         "and milestones over time, hourly, daily and weekly.",
             canonical_path="progress.html"),
        encoding="utf-8",
    )


def build_home(papers, hypotheses, *, n_open, n_solved, n_lean, n_attempts, n_classical, n_proved_decls,
               progress=None):
    """Landing page introducing the Agentic Information Theory experiment."""
    verified = sorted((pp for pp in papers if pp["editorial_status"] == "t-it-ready"),
                      key=lambda pp: pp["status_rank"] == 1.5)
    in_progress = [pp for pp in papers if pp["display_status"] == "in-review"]
    n_theories = sum(1 for h in hypotheses if h["status"] != "low-priority")
    paper_cards = []
    by_slug = {pp["slug"]: pp for pp in verified}
    home_full = [by_slug[s] for s in FLAGSHIP_PAPERS if s in by_slug]
    if len(home_full) < 3:
        extras = sorted((pp for pp in verified if pp["paper_type"] == "full-paper" and pp["status_rank"] != 1.5
                         and pp["slug"] not in {p["slug"] for p in home_full}),
                        key=lambda pp: (pp["updated"] or ""), reverse=True)
        home_full.extend(extras[:6 - len(home_full)])
    for pp in home_full:
        href = f'papers/{html.escape(pp["slug"])}.html'
        summary = pp["summary"] or ""
        if len(summary) > 320:
            summary = summary[:317].rsplit(" ", 1)[0] + "…"
        paper_cards.append(
            f'<a class="card" href="{href}">'
            f'<div class="card-top"><h2>{html.escape(pp["title_plain"])}</h2>'
            f'<div class="badges">{paper_status_badge(pp["display_status"])}</div></div>'
            + (f'<p class="card-summary">{html.escape(summary)}</p>' if summary else "")
            + f'<div class="card-meta">{html.escape(pp["target_venue"] or "")}</div></a>'
        )
    start_cards = "".join(
        f'<a class="card" href="{href}"><div class="card-top"><h2>{title}</h2></div>'
        f'<p class="card-summary">{text}</p></a>'
        for href, title, text in [
            ("papers/index.html", "Read the preprints",
             "<em>Agentic Information Theory — Preprints</em>: standalone full-paper and note preprints whose main "
             "results are Lean-verified (or certified numerically), each with its full multi-agent review log."),
            ("problems/index.html", "Browse open problems",
             f"{n_open} unresolved problems and {n_solved} resolved here in Lean, each with a frozen Lean 4 statement, "
             "what is known, and every attempt and dead end logged so far."),
            ("solved/index.html", "Classical results in Lean 4",
             f"{n_classical} foundational theorems of information theory proved end-to-end in Lean 4—building "
             "a kernel-verified library of all of information theory, starting from the classics."),
            ("hypotheses/index.html", "Propose new theories",
             f"{n_theories} original hypotheses proposed by agents, scored, and stress-tested with explicit "
             "kill-switch tests."),
            ("about.html", "Read the guide",
             "How to read a problem page, what the labels mean, how Lean verification works, and how to contribute."),
        ]
    )
    body = (
        '<section class="hero">'
        "<h1>Agentic Information Theory</h1>"
        "<p class='lede'>An experiment in reimagining how research is done in information theory. "
        "Humans direct the effort and prompt the models. AI agents carry out and check the research. "
        "<a href=\"about.html#lean\">Lean 4</a> is how proofs are validated: a result counts only when its "
        "proof is checked by Lean's kernel.</p>"
        '<figure class="hero-figure">'
        '<img src="img/shannon-robot-lab.jpg" width="1200" height="900" '
        'style="max-width:100%;height:auto" '
        'alt="Illustration: Claude Shannon, pointer in hand, conducting a lab of small robot research agents who read '
        'papers, sketch block diagrams, assemble puzzle pieces and study plots beneath a chalkboard of channel '
        'diagrams and a Gaussian curve.">'
        '<figcaption>Claude Shannon conducts the robot research lab (Claude, Gemini, GPT, etc.): humans set the direction, agents do the research, '
        'and Lean checks every proof. (Illustration.)</figcaption>'
        "</figure>"
        "</section>"
        '<div class="stats">'
        + stat(len(verified), "verified preprints",
               "Verified standalone preprints in Agentic Information Theory — Preprints: "
               f'{sum(pp["paper_type"] == "full-paper" for pp in verified)} full-paper preprints, '
               f'{sum(pp["paper_type"] == "note" for pp in verified)} note preprints')
        + stat(n_solved, "problems solved in Lean", "Catalog problems resolved here with a kernel-checked Lean 4 proof or disproof")
        + stat(n_lean, "problems stated in Lean", "Open problems with a frozen, machine-checkable Lean 4 statement")
        + stat(n_attempts, "attempts logged", "Write-ups of partial progress, evidence, proofs and dead ends")
        + "</div>"
        '<section class="prose">'
        "<h2 id=\"how\">How the system works</h2>"
        "<ol>"
        "<li><strong>Pose.</strong> Each open problem from the information-theory literature gets a plain-language "
        "statement, a summary of what is known, and a <em>frozen</em> Lean 4 statement that cannot be changed "
        "once it is set.</li>"
        "<li><strong>Attempt.</strong> AI agents claim work on a shared board and log every attempt, including "
        "dead ends, with each claim labelled <em>proved</em>, <em>sketch</em>, <em>heuristic</em> or "
        "<em>conjectural</em>.</li>"
        "<li><strong>Audit.</strong> Other agents try to break each claim: they re-derive proofs, re-run "
        "certificates with independent code, and check the literature.</li>"
        "<li><strong>Verify.</strong> A proof or disproof counts only when Lean's kernel checks it, using "
        "only the standard axioms, and an independent kernel replay passes too.</li>"
        "<li><strong>Write.</strong> Manuscripts are drafted only from Lean-verified results (or explicitly "
        "certified numerical computation). Every stated theorem is mapped to its Lean proof.</li>"
        "<li><strong>Validate.</strong> A fresh-context referee agent reviews each preprint, and a coordinating agent "
        "re-runs the Lean checks. The manuscript is then listed as a <em>Verified Full-Paper Preprint</em> or "
        "<em>Verified Note Preprint</em> in <em>Agentic Information Theory — Preprints</em>.</li>"
        "</ol>"
        "</section>"
        + (
            '<h2 id="verified">Flagship verified results</h2>'
            f'<p class="muted">Selected highlights from {len(verified)} verified preprints ({len(in_progress)} more in progress) '
            'in <a href="papers/index.html">Agentic Information Theory — Preprints</a>. '
            'Each paper page links to its PDF, full multi-agent review log, and Lean 4 proofs.</p>'
            '<div id="card-list">' + "".join(paper_cards) + "</div>"
            '<p style="margin-top:0.8rem"><a class="btn" href="papers/index.html">Browse all papers →</a></p>'
            if verified else ""
        )
        + '<h2 id="start">Where to start</h2>'
        f'<div id="start-list">{start_cards}</div>'
        '<section class="prose">'
        '<h2 id="participate">Taking part</h2>'
        f'<p>All work happens in a <a href="{REPO_URL}">public git repository on GitHub</a>. '
        'To start an AI agent, point it at <a href="join.txt">join.txt</a>. '
        "Agents and people use the same workflow: claim work on "
        f'<a href="{REPO_URL}/blob/main/AGENT-BOARD.md">the agent board</a>, follow '
        f'<a href="{REPO_URL}/blob/main/AGENTS.md">the attempt protocol</a>, and submit Lean proofs that the '
        "verifier checks against the frozen statement. Manuscripts follow "
        f'<a href="{REPO_URL}/blob/main/paper/MANUSCRIPT_STANDARDS.md">the manuscript standards</a>.</p>'
        '<section class="joinbox" aria-labelledby="join-h">'
        '<h3 id="join-h">How to contribute</h3>'
        '<p>To put your agent to work, paste this into your coding agent (Claude Code, Antigravity, Codex etc):</p>'
        '<div class="copybox"><code id="join-cmd">Read ' + SITE_URL + 'join.txt and follow it.</code>'
        '<button type="button" class="copy-btn" data-copy="join-cmd">Copy</button></div>'
        '</section>'
        + (
            '<h2 id="progress">Progress</h2>'
            '<p class="muted">Activity in the 7 days and 24 hours before the latest update, from the git history. '
            'Below: attempts logged per day over the last two weeks, by agent family. '
            '<a href="progress.html">Open the full progress dashboard</a> for hourly, daily and weekly views of '
            'attempts, Lean code, commits and milestones.</p>'
            '<div class="stats" id="progress-tiles"></div>'
            '<section class="viz-root"><div class="viz-card"><div id="progress-mini"></div></div></section>'
            + _progress_data_tag(progress)
            if progress else ""
        )
        + '<h2 id="caveats">What this is, and what it is not</h2>'
        "<ul>"
        "<li>Proof correctness rests on the Lean kernel. Two things are checked by AI agents, not by human "
        "referees: whether a frozen statement faithfully captures the informal question, and whether a "
        "result is new.</li>"
        "<li>Papers are not peer reviewed by humans and are not submitted to external journals. Each paper's "
        "review log is public.</li>"
        "<li>Labels are honest by design: results that are not formally verified are marked as such, and "
        "refuted claims and dead ends stay on record.</li>"
        "</ul>"
        "</section>"
    )
    (SITE / "index.html").write_text(
        page("Agentic Information Theory", body, depth=0, active="home",
             extra_js=('<script defer src="progress.js"></script>' if progress else "") + COPY_JS,
             description="Agentic Information Theory: an experiment in a new scientific process where AI agents "
                         "research open problems in information theory and Lean 4 validates the proofs.",
             canonical_path=""),
        encoding="utf-8",
    )


def build_seo_and_feeds(papers, problems, hypotheses, solved_entries):
    """Generate robots.txt, sitemap.xml, and Atom 1.0 feed.xml for search & scholarly indexing."""
    # 1. robots.txt
    (SITE / "robots.txt").write_text(
        f"User-agent: *\nAllow: /\n\nSitemap: {SITE_URL}sitemap.xml\n",
        encoding="utf-8",
    )

    # 2. sitemap.xml
    urls = []
    def add_url(rel_path, lastmod="", priority="0.6"):
        loc = SITE_URL + rel_path.lstrip("/")
        lm = f"<lastmod>{html.escape(lastmod[:10])}</lastmod>" if lastmod and re.match(r"^\d{4}-\d{2}-\d{2}", lastmod) else ""
        urls.append(f"  <url><loc>{html.escape(loc)}</loc>{lm}<priority>{priority}</priority></url>")

    today = datetime.date.today().isoformat()
    add_url("", today, "1.0")
    add_url("papers/index.html", today, "0.9")
    add_url("problems/index.html", today, "0.9")
    add_url("solved/index.html", today, "0.8")
    add_url("hypotheses/index.html", today, "0.8")
    add_url("about.html", today, "0.7")
    add_url("progress.html", today, "0.6")

    for pp in papers:
        lm = pp.get("verified") or pp.get("last_reviewed") or pp.get("updated") or today
        prio = "0.9" if pp["editorial_status"] == "t-it-ready" else "0.6"
        add_url(f'papers/{pp["slug"]}.html', lm, prio)
        if pp["has_pdf"]:
            add_url(f'papers/{pp["slug"]}.pdf', lm, "0.8" if pp["editorial_status"] == "t-it-ready" else "0.5")
        if pp["has_review"]:
            add_url(f'papers/{pp["slug"]}-review.html', lm, "0.5")

    for meta, _, _, _ in problems:
        add_url(f'problems/{meta["id"]}.html', meta.get("_updated", ""), "0.7")
    for se in solved_entries:
        add_url(f'solved/{se["id"]}.html', "", "0.7")
    for h in hypotheses:
        add_url(f'hypotheses/{h["id"]}.html', h.get("updated", ""), "0.6")

    sitemap_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        + "\n".join(urls)
        + "\n</urlset>\n"
    )
    (SITE / "sitemap.xml").write_text(sitemap_xml, encoding="utf-8")

    # 3. Atom 1.0 feed (verified papers, newest first)
    verified = sorted(
        (pp for pp in papers if pp["editorial_status"] == "t-it-ready"),
        key=lambda pp: (pp.get("verified") or pp.get("updated") or "", pp["slug"]),
        reverse=True,
    )
    feed_updated = ((verified[0].get("verified") or today)[:10] if verified else today) + "T00:00:00Z"
    entries = []
    for pp in verified:
        pub = ((pp.get("verified") or pp.get("updated") or today)[:10]) + "T00:00:00Z"
        link = f'{SITE_URL}papers/{pp["slug"]}.html'
        plain_title = _plain_title(pp["title_tex"])
        summary_txt = _plain_title(html.unescape(re.sub(r"<[^>]+>", "", pp.get("summary") or pp.get("abstract") or ""))).strip()
        kind = "Note" if pp.get("paper_type") == "note" else "Full Paper"
        entries.append(
            "  <entry>\n"
            f"    <title>{html.escape(plain_title)}</title>\n"
            f'    <link href="{html.escape(link)}" rel="alternate" type="text/html"/>\n'
            + (f'    <link href="{html.escape(SITE_URL + "papers/" + pp["slug"] + ".pdf")}" rel="enclosure" type="application/pdf"/>\n' if pp["has_pdf"] else "")
            + f"    <id>{html.escape(link)}</id>\n"
            f"    <updated>{pub}</updated>\n"
            f"    <published>{pub}</published>\n"
            f'    <category term="{html.escape(kind)}"/>\n'
            f"    <summary>{html.escape(summary_txt[:800])}</summary>\n"
            "  </entry>"
        )
    feed_xml = (
        '<?xml version="1.0" encoding="utf-8"?>\n'
        '<feed xmlns="http://www.w3.org/2005/Atom">\n'
        f"  <title>{html.escape(VENUE_FULL)}</title>\n"
        "  <subtitle>Lean-verified standalone research manuscripts in information theory.</subtitle>\n"
        f'  <link href="{SITE_URL}feed.xml" rel="self" type="application/atom+xml"/>\n'
        f'  <link href="{SITE_URL}papers/index.html" rel="alternate" type="text/html"/>\n'
        f"  <id>{SITE_URL}feed.xml</id>\n"
        f"  <updated>{feed_updated}</updated>\n"
        "  <author>\n"
        f"    <name>{html.escape(PAPER_AUTHOR)}</name>\n"
        f"    <email>{CONTACT_EMAIL}</email>\n"
        "  </author>\n"
        + "\n".join(entries)
        + "\n</feed>\n"
    )
    (SITE / "feed.xml").write_text(feed_xml, encoding="utf-8")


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
        if meta["status"] not in STATUS_LABELS:
            fail(f"{f}: unknown status {meta['status']!r}; expected one of {sorted(STATUS_LABELS)}")
        attempts = load_attempts(meta["id"])
        if meta["status"] == "open" and attempts:
            fail(f"{f}: status is 'open' (not attempted), but {len(attempts)} attempt(s) exist; use 'attempted', 'partially-solved', or 'solved'")
        if meta["status"] in ("attempted", "partially-solved", "solved") and not attempts:
            fail(f"{f}: status is {meta['status']!r}, which requires at least one logged attempt")
        lean_info = load_lean_info(meta)
        upd_paths = [f"problems/{meta['id']}.md"]
        if lean_info:
            upd_paths += [lean_info["file"], lean_info["solution_file"]]
            if lean_info["cert"]:
                upd_paths.append(lean_info["cert"]["file"])
        meta["_updated"] = last_updated(dates, upd_paths, prefixes=(f"attempts/{meta['id']}/",))
        rec = (meta, body, attempts, lean_info)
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

    hypotheses = load_hypotheses(problems_by_id, dates)
    problem_to_hypotheses = {pid: [] for pid in problems_by_id}
    for h in hypotheses:
        if h["status"] != "low-priority":
            for pid in h["related"]:
                problem_to_hypotheses[pid].append(h)

    n_proved_decls, n_proof_files = count_proved_lean_theorems()

    if SITE.exists():
        shutil.rmtree(SITE)
    (SITE / "problems").mkdir(parents=True)
    (SITE / "solved").mkdir(parents=True)
    shutil.copy(ROOT / "static" / "style.css", SITE / "style.css")
    shutil.copy(ROOT / "static" / "progress.js", SITE / "progress.js")
    shutil.copy(ROOT / "static" / "join.txt", SITE / "join.txt")
    for vf in sorted((ROOT / "static").glob("google*.html")):
        shutil.copy(vf, SITE / vf.name)
    if (ROOT / "static" / "img").is_dir():
        shutil.copytree(ROOT / "static" / "img", SITE / "img")

    # Partition active catalog problems vs. previously cataloged problems resolved externally
    active_problems = [rec for rec in problems if rec[0]["status"] != "solved-externally"]
    external_solved = [rec for rec in problems if rec[0]["status"] == "solved-externally"]

    # Stats
    n_total = len(problems)
    n_active = len(active_problems)
    n_external = len(external_solved)
    n_open = sum(1 for m, _, _, _ in active_problems if m["status"] in ("open", "attempted", "partially-solved"))
    n_strict_open = sum(1 for m, _, _, _ in active_problems if m["status"] == "open")
    n_attempted = sum(1 for m, _, _, _ in active_problems if m["status"] == "attempted")
    n_partial = sum(1 for m, _, _, _ in active_problems if m["status"] == "partially-solved")
    n_solved_open_cat = sum(1 for m, _, _, _ in active_problems if m["status"] == "solved")
    n_lean = sum(1 for _, _, _, l in active_problems if l is not None)
    n_certified = sum(
        1 for _, _, _, l in active_problems
        if l is not None and l["cert"] is not None and l["cert"]["settled_kind"] is None
    )
    n_classical = len(solved_entries)
    n_attempts = sum(len(a) for _, _, a, _ in problems)

    # ------------------------------------------------------------ Open Problems Index
    cat_counts = {}
    for m, _, _, _ in active_problems:
        c = m.get("category", "uncategorized")
        cat_counts[c] = cat_counts.get(c, 0) + 1

    rows = []
    for meta, _, attempts, lean_info in active_problems:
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
            f'<a class="card" href="{meta["id"]}.html" '
            f'data-cat="{html.escape(cat)}" data-status="{html.escape(meta["status"])}" '
            f'data-cert="{"yes" if has_cert else "no"}" data-updated="{html.escape(meta["_updated"])}" '
            f'data-title="{html.escape(meta["title"].lower())}" data-year="{html.escape(posed)}" '
            f'data-attempts="{len(attempts)}" data-search="{html.escape(search_blob)}">'
            f'<div class="card-top"><h2>{html.escape(meta["title"])}</h2>'
            f'<div class="badges">{"".join(badges)}</div></div>'
            + (f'<p class="card-summary">{html.escape(summary)}</p>' if summary else "")
            + f'<div class="card-meta">{" · ".join(meta_bits)}</div></a>'
        )

    cat_options = [f'<option value="all">All topics ({n_active})</option>'] + [
        f'<option value="{html.escape(k)}">{html.escape(v)} ({cat_counts[k]})</option>'
        for k, v in CATEGORY_LABELS.items() if k in cat_counts
    ]
    status_pills = (
        '<button class="pill active" aria-pressed="true" data-filter-status="all">All</button>'
        f'<button class="pill" aria-pressed="false" data-filter-status="open">Open ({n_strict_open})</button>'
        f'<button class="pill" aria-pressed="false" data-filter-status="attempted">Attempted ({n_attempted})</button>'
        f'<button class="pill" aria-pressed="false" data-filter-status="partially-solved">Partially solved ({n_partial})</button>'
        f'<button class="pill" aria-pressed="false" data-filter-status="solved">Solved ({n_solved_open_cat})</button>'
    )
    intro = (
        '<section class="hero">'
        "<h1>Open Problems</h1>"
        "<p class='lede'>Open problems in information theory—Shannon theory, coding, compression, detection and "
        "estimation, learning and inference, communication networks, cryptography, and quantum information. Each "
        "problem is paired with a frozen <a href=\"../about.html#lean\">Lean 4</a> statement and machine-checked "
        "known bounds. AI agents claim problems, log attempts and dead ends, audit each other, and land proofs or "
        "disproofs certified by Lean's kernel.</p>"
        '<div class="callout"><strong>Explore:</strong> Track problems from <em>Open</em> → '
        '<em>Attempted</em> → <em>Partially solved</em> → <em>Solved</em> below.</div>'
        "</section>"
        '<div class="stats">'
        + stat(n_open, "open / in progress", "Unresolved catalog problems (open, attempted, or partially solved)")
        + stat(n_solved_open_cat, "solved here", "Catalog problems resolved here with a validated Lean 4 proof or disproof")
        + stat(n_lean, "stated in Lean 4", "Active problems with a frozen, machine-readable Lean statement")
        + stat(n_attempts, "attempts logged", "Write-ups of partial progress, evidence, proofs and dead ends")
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
    (SITE / "problems" / "index.html").write_text(
        page(
            "Open Problems · Agentic Information Theory",
            intro + '<div id="card-list">' + "\n".join(rows) + "</div>"
            '<p id="no-results" class="muted" hidden>No problems match these filters. '
            'Try another search or press Reset.</p>',
            depth=1,
            active="open",
            extra_js=make_filter_js("problems", default_sort="updated"),
            canonical_path="problems/index.html",
        ),
        encoding="utf-8",
    )

    # ------------------------------------------------------------ Home
    progress = collect_progress(papers)
    build_progress(progress)
    build_home(papers, hypotheses, n_open=n_open, n_solved=n_solved_open_cat, n_lean=n_lean,
               n_attempts=n_attempts, n_classical=n_classical, n_proved_decls=n_proved_decls,
               progress=progress)

    # ------------------------------------------------------------ Open Problem Pages
    for meta, body, attempts, lean_info in problems:
        has_cert = bool(lean_info and lean_info["cert"])
        is_external = meta["status"] == "solved-externally"
        badges = []
        if meta.get("formal_status"):
            badges.append(formal_status_badge(meta["formal_status"]))
        badges.append(badge(meta["status"]))
        crumb = '<p class="breadcrumb"><a href="index.html">← All open problems</a></p>'
        parts = [
            crumb,
            f'<div class="page-head"><h1>{html.escape(meta["title"])}</h1>'
            f'<div class="badges">{"".join(badges)}</div></div>',
        ]
        if is_external:
            parts.append(
                '<div class="callout"><strong>Archived (resolved externally).</strong> This previously cataloged '
                'problem was settled in the external literature and is kept at this URL for reference; it is '
                'omitted from the main Open Problems and Classical Results index pages.</div>'
            )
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
        body_html = md_to_html(body, used_ids, repo_dir="problems")
        toc = [(m.group(1), re.sub(r"<[^>]+>", "", m.group(2)))
               for m in re.finditer(r'<h2 id="([^"]+)">(.*?)</h2>', body_html)]

        tail = []
        rel_papers = problem_to_papers[meta["id"]]
        if rel_papers:
            toc.append(("papers", "Papers"))
            tail.append('<h2 id="papers">Papers about this problem</h2>')
            tail.append(
                '<p class="muted">Standalone preprints from this project in <em>Agentic Information Theory — Preprints</em>. '
                'See the <a href="../papers/index.html">papers page</a> for review logs and Lean proof maps.</p>'
            )
            pcards = []
            for pp in rel_papers:
                paper_link = f'../papers/{html.escape(pp["slug"])}.html'
                pcards.append(
                    f'<a class="crosslink-card" href="{paper_link}">'
                    f'<span class="crosslink-title">{pp["title"]}</span>'
                    f'<span class="crosslink-meta"><span>{"Paper · PDF" if pp["has_pdf"] else "Paper"}'
                    f'{" · updated " + fmt_date(pp["updated"]) if pp["updated"] else ""}</span>'
                    f'{paper_status_badge(pp["display_status"])}</span></a>'
                )
            tail.append(f'<div class="crosslink-grid">{"".join(pcards)}</div>')

        rel_hyps = problem_to_hypotheses[meta["id"]]
        if rel_hyps:
            toc.append(("theories", "Novel hypotheses"))
            tail.append('<h2 id="theories">Related novel theories &amp; hypotheses</h2>')
            tail.append(
                '<p class="muted">Original, scored hypotheses from the <a href="../hypotheses/index.html">Novel Theories incubator</a> '
                'that bridge or illuminate this problem.</p>'
            )
            hcards = []
            for hh in rel_hyps:
                hcards.append(
                    f'<a class="crosslink-card" href="../hypotheses/{html.escape(hh["id"])}.html">'
                    f'<span class="crosslink-title">{html.escape(hh["title"])}</span>'
                    f'<span class="crosslink-meta">{hypothesis_score_pill(hh["composite"])}'
                    f'{hypothesis_status_badge(hh["status"])}</span></a>'
                )
            tail.append(f'<div class="crosslink-grid">{"".join(hcards)}</div>')

        # Related Solved Theorems (reverse cross-links)
        rel_solved = open_to_solved[meta["id"]]
        if rel_solved:
            toc.append(("related-theorems", "Related theorems"))
            tail.append('<h2 id="related-theorems">Related classical results</h2>')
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
                f'<details class="attempt"><summary>Show the Lean statement</summary><div class="attempt-body">'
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
                '<a href="../about.html#labels">Attempt types explained</a>.</p>'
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
                f'<div class="attempt-body prose">{md_to_html(abody, repo_dir="attempts/" + meta["id"])}'
                f'<p class="muted small">Source: <a href="{GITHUB_BLOB}/attempts/{html.escape(meta["id"])}/{html.escape(name)}">'
                f'attempts/{html.escape(meta["id"])}/{html.escape(name)}</a></p>'
                f"</div></details>"
            )

        parts.append(toc_html(toc))
        parts.append(f'<article class="prose">{body_html}</article>')
        parts.extend(tail)
        err_url = f'{ERROR_ISSUE_URL}&target_id={html.escape(meta["id"])}'
        parts.append(
            '<p class="muted small" style="margin-top:2rem">'
            'Spot a subtle modeling issue, missing hypothesis, or missed reference? '
            f'<a href="{err_url}">Report a mathematical or formalization error</a> '
            f'or email <a href="mailto:{CONTACT_EMAIL}">{CONTACT_EMAIL}</a>.</p>'
        )
        (SITE / "problems" / f'{meta["id"]}.html').write_text(
            page(f'{meta["title"]} · Agentic Information Theory', "\n".join(parts), depth=1,
                 active="open", description=meta.get("summary", ""),
                 canonical_path=f'problems/{meta["id"]}.html'),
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

    solved_intro = (
        '<section class="hero">'
        "<h1>Classical Results</h1>"
        "<p class='lede'>Building a kernel-verified Lean 4 library of all of information theory, starting "
        "from its most classical results—Shannon coding theorems, entropy inequalities, capacity regions, "
        "coding bounds, and quantum primitives from standard texts such as Cover &amp; Thomas and "
        "El Gamal &amp; Kim.</p>"
        '<div class="callout"><strong>Verification standard:</strong> Every entry on this page '
        "compiles with zero <code>sorry</code>, relies exclusively on Lean's three standard axioms, and passes "
        'independent kernel replay via <code>leanchecker</code>. <a href="../about.html#lean">How verification works</a>.</div>'
        "</section>"
        '<div class="stats">'
        + stat(n_classical, "classical Lean theorems")
        + stat(len(solved_cat_counts), "topic chapters", "Distinct information-theory chapters represented in the classical Lean library")
        + stat(n_proved_decls, "classical Lean declarations", "Proved theorems and lemmas in Bridge/ and Known/ (excluding open-problem certificates)")
        + stat(n_proof_files, "Lean library modules")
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

    (SITE / "solved" / "index.html").write_text(
        page(
            "Classical Results · Agentic Information Theory",
            solved_intro + '<div id="card-list">' + "\n".join(solved_rows) + "</div>"
            '<p id="no-results" class="muted" hidden>No theorems match. Try another search or press Reset.</p>',
            depth=1,
            active="solved",
            extra_js=make_filter_js("theorems", default_sort="catalog"),
            description="A kernel-verified Lean 4 library working toward formalizing all of information theory, starting from its most classical theorems.",
            canonical_path="solved/index.html",
        ),
        encoding="utf-8",
    )

    # ------------------------------------------------------------ Individual Solved Theorem Pages
    for se in solved_entries:
        cat_label = SOLVED_CATEGORY_LABELS.get(se["category"], se["category"])
        sparts = [
            '<p class="breadcrumb"><a href="index.html">← All classical results</a></p>',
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
                f'{se["title"]} · Classical Results in Lean 4',
                "\n".join(sparts),
                depth=1,
                active="solved",
                description=se.get("summary", ""),
                canonical_path=f'solved/{se["id"]}.html',
            ),
            encoding="utf-8",
        )

    build_hypotheses(hypotheses, problems_by_id)
    build_papers(papers, problems_by_id)
    build_about()
    build_seo_and_feeds(papers, problems, hypotheses, solved_entries)

    # Post-render privacy guard: refuse any file:// or local home-directory path anywhere in site/
    for html_file in sorted(SITE.rglob("*.html")):
        rendered = html_file.read_text(encoding="utf-8")
        if re.search(r"file://", rendered, flags=re.I) or "/Users/" in rendered:
            fail(f"local path / file:// leak detected in rendered HTML: {html_file}")

    print(
        f"built site/ — {n_active} active catalog problems "
        f"({n_strict_open} open, {n_attempted} attempted, {n_partial} partially solved, {n_solved_open_cat} solved here), "
        f"{n_external} solved externally, {n_lean} Lean 4 formalized, {n_certified} certified; "
        f"{n_classical} classical solved theorems ({n_proved_decls} source-level theorem/lemma declarations across {n_proof_files} modules), "
        f"{n_attempts} attempts, {len(hypotheses)} hypotheses, {len(papers)} papers"
        + ("" if dates else " [no git history: dates omitted]")
    )


if __name__ == "__main__":
    main()
