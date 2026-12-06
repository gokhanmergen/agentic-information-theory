#!/usr/bin/env python3
"""Generate Zenodo deposit metadata for the repository (.zenodo.json) and accepted papers.

Zenodo gives each accepted paper (and repository release) a permanent DOI, automatic
indexing in Google Scholar, OpenAlex, Semantic Scholar, DataCite, and OpenAIRE, and an
archival bundle of PDF + LaTeX + Lean 4 verification context.

Usage:
  python3 scripts/export_zenodo_metadata.py --write-repo-zenodo
  python3 scripts/export_zenodo_metadata.py --out-dir /tmp/zenodo-deposits
"""
import argparse
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
PAPER_DIR = ROOT / "paper"
SITE_URL = "https://www.gokhanmergen.com/agentic-information-theory/"
REPO_URL = "https://github.com/gokhanmergen/agentic-information-theory"
AUTHOR_NAME = "Mergen, Gökhan"
EMPLOYER_DISCLAIMER = (
    "The research of Gökhan Mergen was conducted in his personal capacity and outside the scope "
    "of his employment with Alphabet Inc. The views expressed are his own and do not necessarily "
    "reflect those of his employer."
)
# Accepted manuscripts whose results are neither Lean-verified nor numerically proved
# (a synthesis of known results; a methodology paper). They are not deposited on Zenodo.
NOT_VERIFIED_SLUGS = {"bs-zic-capacity", "catalog-methodology"}


def parse_frontmatter(path: pathlib.Path) -> dict:
    text = path.read_text(encoding="utf-8")
    m = re.match(r"---\n(.*?)\n---", text, re.S)
    meta = {}
    if not m:
        return meta
    for line in m.group(1).splitlines():
        if ":" in line and not line.startswith(" ") and not line.strip().startswith("#"):
            k, v = line.split(":", 1)
            v = v.strip()
            if not v.startswith(('"', "'")):
                v = re.sub(r"\s+#.*$", "", v).strip()
            meta[k.strip()] = v.strip('"').strip("'")
    return meta


def extract_field(tex: str, macro: str) -> str:
    idx = tex.find(f"\\{macro}{{")
    if idx < 0:
        return ""
    start = idx + len(macro) + 1
    depth = 0
    for i in range(start, len(tex)):
        if tex[i] == "{":
            depth += 1
        elif tex[i] == "}":
            depth -= 1
            if depth == 0:
                return " ".join(tex[start + 1:i].split())
    return ""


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


def _plain_math(expr: str) -> str:
    s = expr
    for pat, rep in _MATH_SUBS:
        s = re.sub(pat, rep, s)
    s = s.replace("\\{", "{").replace("\\}", "}").replace("\\|", "‖")
    s = re.sub(r"\\[,;:!]", " ", s)
    s = re.sub(r"\\[A-Za-z]+\s*", " ", s)
    return re.sub(r"[{}]", "", s)


def strip_latex(s: str) -> str:
    s = re.sub(r"\\([`'^\"~=.])\{?([A-Za-z])\}?", lambda m: {
        "'": {"e": "é", "u": "ú", "a": "á", "o": "ó", "i": "í", "E": "É", "U": "Ú"},
        '"': {"o": "ö", "u": "ü", "a": "ä", "O": "Ö", "U": "Ü", "A": "Ä"},
        "`": {"e": "è", "a": "à"},
    }.get(m.group(1), {}).get(m.group(2), m.group(2)), s)
    s = s.replace("\\\\", " ").replace("\\-", "")
    s = re.sub(r"\\(?:emph|textit|textbf|textrm|text|mathrm|texttt)\{([^{}]*)\}", r"\1", s)
    s = s.replace("---", " — ").replace("--", "–").replace("~", " ").replace(r"\ ", " ")
    s = re.sub(r"\\\((.*?)\\\)", lambda m: _plain_math(m.group(1)), s)
    s = re.sub(r"\$([^$]*)\$", lambda m: _plain_math(m.group(1)), s)
    s = s.replace("\\%", "%").replace("\\&", "&").replace("\\_", "_")
    s = re.sub(r"\\[,;:!]", " ", s)
    s = re.sub(r"\\[A-Za-z]+\s*", "", s).replace("{", "").replace("}", "")
    return " ".join(s.split())


def repo_zenodo_metadata() -> dict:
    return {
        "title": "Agentic Information Theory: Lean 4 Open Problems, Proofs, and Manuscripts",
        "upload_type": "software",
        "description": (
            "A collaborative agentic research platform for Lean 4 kernel-verified proofs and "
            "disproofs of open problems in information theory. Includes 150+ open problems "
            "paired with frozen Lean 4 + Mathlib statements, machine-checked certificates, "
            "classical textbook theorem libraries, structured research attempts, and standalone "
            "manuscripts of the AI (Agentic) Transactions on Information Theory. "
            "Independent open-access project; not affiliated with IEEE."
        ),
        "creators": [{"name": AUTHOR_NAME}],
        "keywords": [
            "information theory",
            "Lean 4",
            "Mathlib",
            "formal verification",
            "open problems",
            "automated theorem proving",
            "Shannon theory",
            "coding theory",
        ],
        "license": "apache-2.0",
        "access_right": "open",
        "related_identifiers": [
            {"identifier": SITE_URL, "relation": "isSupplementedBy", "scheme": "url"},
            {"identifier": REPO_URL, "relation": "isSupplementTo", "scheme": "url"},
        ],
    }


def paper_zenodo_metadata(d: pathlib.Path) -> dict | None:
    rev = d / "REVIEW.md"
    tex_p = d / "main.tex"
    if not (rev.is_file() and tex_p.is_file()):
        return None
    meta = parse_frontmatter(rev)
    if meta.get("editorial_status") != "t-it-ready":
        return None
    tex = tex_p.read_text(encoding="utf-8")
    title = strip_latex(extract_field(tex, "title")) or d.name
    abs_m = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", tex, re.S)
    abstract = strip_latex(abs_m.group(1)) if abs_m else meta.get("verdict_summary", "")
    kw_m = re.search(r"\\begin\{IEEEkeywords\}(.*?)\\end\{IEEEkeywords\}", tex, re.S)
    keywords = [k.strip().rstrip(".") for k in strip_latex(kw_m.group(1)).split(",") if k.strip()] if kw_m else []
    slug = d.name
    dedup_kw = []
    seen_kw = set()
    for kw in keywords + ["information theory", "Lean 4", "formal verification"]:
        if kw.lower() not in seen_kw:
            seen_kw.add(kw.lower())
            dedup_kw.append(kw)
    if slug in NOT_VERIFIED_SLUGS:
        return None
    kind = "Note" if meta.get("paper_type") == "note" else "Full Paper"
    return {
        "metadata": {
            "title": title,
            "upload_type": "publication",
            "publication_type": "preprint",
            "publication_date": meta.get("accepted") or meta.get("last_reviewed") or "2026-12-05",
            "description": abstract,
            "creators": [{"name": AUTHOR_NAME}],
            "keywords": dedup_kw,
            "license": "cc-by-4.0",
            "access_right": "open",
            "notes": (
                f"Accepted as a {kind} in the AI (Agentic) Transactions on Information Theory "
                "(independent open-access venue; not affiliated with IEEE). The research, drafting and "
                "checking were carried out by AI agents under the author's direction; the main results are "
                "validated by Lean 4 proofs or certified numerical computation and cross-checked by "
                "independent agents. No separate human peer review was performed. " + EMPLOYER_DISCLAIMER
            ),
            "related_identifiers": [
                {"identifier": f"{SITE_URL}papers/{slug}.html", "relation": "isIdenticalTo", "scheme": "url"},
                {"identifier": f"{REPO_URL}/tree/main/paper/{slug}", "relation": "isSupplementedBy", "scheme": "url"},
            ],
        }
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--write-repo-zenodo", action="store_true", help="Write .zenodo.json at repository root")
    ap.add_argument("--out-dir", type=pathlib.Path, help="Export per-paper Zenodo deposit JSON files")
    args = ap.parse_args()

    if args.write_repo_zenodo:
        out = ROOT / ".zenodo.json"
        out.write_text(json.dumps(repo_zenodo_metadata(), indent=2) + "\n", encoding="utf-8")
        print(f"Wrote {out.relative_to(ROOT)}")

    if args.out_dir:
        args.out_dir.mkdir(parents=True, exist_ok=True)
        count = 0
        for d in sorted(p for p in PAPER_DIR.iterdir() if p.is_dir()):
            payload = paper_zenodo_metadata(d)
            if payload:
                (args.out_dir / f"{d.name}.zenodo.json").write_text(
                    json.dumps(payload, indent=2) + "\n", encoding="utf-8"
                )
                count += 1
        print(f"Exported {count} accepted-paper Zenodo metadata files to {args.out_dir}")

    if not args.write_repo_zenodo and not args.out_dir:
        ap.print_help()
    return 0


if __name__ == "__main__":
    sys.exit(main())
