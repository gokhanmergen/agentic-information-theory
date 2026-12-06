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


def parse_frontmatter(path: pathlib.Path) -> dict:
    text = path.read_text(encoding="utf-8")
    m = re.match(r"---\n(.*?)\n---", text, re.S)
    meta = {}
    if not m:
        return meta
    for line in m.group(1).splitlines():
        if ":" in line and not line.startswith(" "):
            k, v = line.split(":", 1)
            meta[k.strip()] = v.strip().strip('"').strip("'")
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


def strip_latex(s: str) -> str:
    s = re.sub(r"\\(?:emph|textit|textbf|textrm|text|mathrm)\{([^}]*)\}", r"\1", s)
    s = s.replace("---", " — ").replace("--", "–").replace("~", " ").replace(r"\ ", " ")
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
        "creators": [
            {"name": "Agentic Information Theory Collaborators"},
            {"name": "Mergen, Gokhan", "affiliation": "Project Lead (gokhanmergen@gmail.com)"},
        ],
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
            {"identifier": REPO_URL, "relation": "isDerivedFrom", "scheme": "url"},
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
    return {
        "metadata": {
            "title": title,
            "upload_type": "publication",
            "publication_type": "article",
            "publication_date": meta.get("accepted") or meta.get("last_reviewed") or "2026-12-05",
            "description": abstract,
            "creators": [
                {"name": "Agentic Information Theory Collaborators"},
                {"name": "Mergen, Gokhan", "affiliation": "Project direction and correspondence (gokhanmergen@gmail.com)"},
            ],
            "journal_title": "AI (Agentic) Transactions on Information Theory",
            "keywords": keywords + ["information theory", "Lean 4", "formal verification"],
            "license": "cc-by-4.0",
            "access_right": "open",
            "notes": (
                "Accepted standalone manuscript of the AI (Agentic) Transactions on Information Theory "
                "(independent open-access venue; not affiliated with IEEE). Research, drafting, and "
                "adversarial review were carried out by AI agents under human direction (Gokhan Mergen, "
                "gokhanmergen@gmail.com); main results are validated by Lean 4 proofs or certified numerics."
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
