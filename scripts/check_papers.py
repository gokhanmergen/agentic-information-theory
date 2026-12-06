#!/usr/bin/env python3
"""Automated quality, metadata, leakage, BibTeX, and compilation gate for paper/*/.

Checks every manuscript directory under paper/<slug>/ against paper/MANUSCRIPT_STANDARDS.md:
  1. Required files present: main.tex, references.bib, main.pdf, README.md, REVIEW.md.
  2. Date stamp matches REVIEW.md frontmatter (via stamp_paper_dates.py).
  3. Required scholarly metadata in main.tex:
       - \\hypersetup{...} with pdftitle/pdfauthor/pdfsubject/pdfkeywords
       - Project lead & contact email (gokhanmergen@gmail.com)
       - Canonical companion page URL (www.gokhanmergen.com/agentic-information-theory/papers/<slug>.html)
       - Public repository URL (github.com/gokhanmergen/agentic-information-theory)
       - IEEE non-affiliation disclaimer
       - Author employer disclaimer (personal capacity; Alphabet Inc.)
       - Venue/year in \\markboth
  4. Standalone check (zero internal codebase/catalog leakage in non-methodology papers).
  5. Zero uncited BibTeX entries in references.bib.
  6. Backing Lean modules referenced in REVIEW.md exist under lean/InfoTheory/.
  7. Optional (--compile [slug...]): compile with `tectonic -X compile main.tex` and fail on
     errors, undefined refs/citations, hyperref warnings, or overfull hboxes.

Usage:
  python3 scripts/check_papers.py                     # check all papers (no LaTeX compile)
  python3 scripts/check_papers.py --compile           # check + compile all papers
  python3 scripts/check_papers.py --compile slug1 ... # check all, compile listed slugs
"""
import argparse
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
PAPER_DIR = ROOT / "paper"
LEAN_DIR = ROOT / "lean"

SITE_PAPER_PREFIX = "https://www.gokhanmergen.com/agentic-information-theory/papers/"
REPO_URL = "https://github.com/gokhanmergen/agentic-information-theory"
CONTACT_EMAIL = "gokhanmergen@gmail.com"

# Methodology papers legitimately discuss repo/catalog architecture.
METHODOLOGY_SLUGS = {"catalog-methodology"}

FORBIDDEN_PATTERNS = [
    (r"\b(?:this catalog|open-problems catalog|catalog formulation|frozen statement)\b", "internal catalog/statement jargon"),
    (r"\bInfoTheory\.(?:Problems|Solutions|PaperProofs|Known|Bridge|Core)\b", "internal Lean module path"),
    (r"\bSTATEMENT_LOCK\.json\b", "internal lockfile name"),
    (r"\bverify_proof\.py\b", "internal verifier script"),
    (r"\bCheckSolution\.lean\b", "internal checker script"),
    (r"\bAGENT-BOARD\.md\b", "internal agent board"),
    (r"\bREVIEW\.md\b", "internal review file"),
    (r"\bEDITORIAL\.md\b", "internal editorial file"),
    (r"\btrustLevel\s*:=\s*0\b", "internal verifier detail"),
    (r"\bleanchecker\b", "internal CLI tool name"),
    (r"\\usepackage(?:\[[^\]]*\])?\{amsthm\}", "forbidden amsthm package (use IEEEtran native theorems)"),
    (r"\\tableofcontents\b", "forbidden \\tableofcontents in IEEEtran manuscript"),
    (r"file://|/Users/", "local filesystem path leak"),
    (r"AI \(Agentic\) Trans", "retired venue banner (use clean preprint style)"),
]


def parse_bib_keys(bib_text: str) -> list[str]:
    return re.findall(r"@\w+\s*\{\s*([^,\s]+)\s*,", bib_text)


def parse_cited_keys(tex_text: str) -> set[str]:
    # Strip LaTeX comments before scanning \cite{...}
    stripped = re.sub(r"(?<!\\)%[^\n]*", "", tex_text)
    keys = set()
    for m in re.finditer(r"\\cite[a-zA-Z]*(?:\[[^\]]*\]){0,2}\{([^}]*)\}", stripped):
        for k in m.group(1).split(","):
            k = k.strip()
            if k:
                keys.add(k)
    return keys


def check_paper(d: pathlib.Path, do_compile: bool) -> list[str]:
    slug = d.name
    errs: list[str] = []

    for req in ("main.tex", "references.bib", "main.pdf", "README.md", "REVIEW.md"):
        if not (d / req).is_file():
            errs.append(f"missing required file {req}")
    if not (d / "main.tex").is_file():
        return errs

    tex = (d / "main.tex").read_text(encoding="utf-8")

    # Required scholarly metadata
    tex_no_comments = re.sub(r"(?<!\\)%[^\n]*", "", tex)
    hs_idx = tex_no_comments.find("\\hypersetup{")
    if hs_idx < 0:
        errs.append("missing \\hypersetup PDF metadata block")
    else:
        depth, hs_end = 0, hs_idx
        for idx in range(hs_idx + len("\\hypersetup"), len(tex_no_comments)):
            if tex_no_comments[idx] == "{":
                depth += 1
            elif tex_no_comments[idx] == "}":
                depth -= 1
                if depth == 0:
                    hs_end = idx
                    break
        hs_block = tex_no_comments[hs_idx:hs_end + 1]
        for fld in ("pdftitle", "pdfauthor", "pdfsubject", "pdfkeywords"):
            if fld not in hs_block:
                errs.append(f"\\hypersetup missing {fld}")
    if CONTACT_EMAIL not in tex:
        errs.append(f"missing contact email ({CONTACT_EMAIL}) in \\thanks")
    expected_url = f"{SITE_PAPER_PREFIX}{slug}.html"
    if expected_url not in tex:
        errs.append(f"missing canonical companion page URL ({expected_url}) in \\thanks")
    if REPO_URL not in tex:
        errs.append(f"missing public repository URL ({REPO_URL}) in \\thanks")
    if "outside the scope of his" not in " ".join(tex.split()) or "Alphabet Inc." not in tex:
        errs.append("missing author employer disclaimer (personal capacity, Alphabet Inc.) in \\section*{Acknowledgment}")
    else:
        ack_idx = tex_no_comments.find("\\section*{Acknowledgment}")
        if ack_idx < 0 or "Alphabet Inc." not in tex_no_comments[ack_idx:]:
            errs.append("author employer disclaimer (Alphabet Inc.) must appear in \\section*{Acknowledgment}, not in \\thanks")
    mb_m = re.search(r"\\markboth\{([^}]*)\}", tex_no_comments)
    if not mb_m or not mb_m.group(1).strip():
        errs.append("missing short title in \\markboth running header")
    elif re.search(r"AI \(Agentic\)|Transactions on Information Theory|Trans\.\s*\\?\s*Inf\.", mb_m.group(1)):
        errs.append("\\markboth should contain only the short paper title (no venue banner)")

    # Standalone leakage checks (non-methodology papers)
    if slug not in METHODOLOGY_SLUGS:
        for pat, desc in FORBIDDEN_PATTERNS:
            if re.search(pat, tex_no_comments, re.I):
                errs.append(f"forbidden {desc} matched pattern {pat!r}")
        if (d / "references.bib").is_file():
            bib_text = (d / "references.bib").read_text(encoding="utf-8")
            for pat, desc in FORBIDDEN_PATTERNS:
                if re.search(pat, bib_text, re.I):
                    errs.append(f"references.bib forbidden {desc} matched pattern {pat!r}")

    # BibTeX check: zero uncited entries
    if (d / "references.bib").is_file():
        bib_keys = parse_bib_keys((d / "references.bib").read_text(encoding="utf-8"))
        cited = parse_cited_keys(tex)
        if "\\nocite{*}" not in tex:
            uncited = [k for k in bib_keys if k not in cited]
            if uncited:
                errs.append(f"uncited BibTeX entries ({len(uncited)}): {', '.join(uncited[:5])}")

    # README plain-language summary check
    if (d / "README.md").is_file():
        if "**Plain-language summary:**" not in (d / "README.md").read_text(encoding="utf-8"):
            errs.append("README.md missing '**Plain-language summary:**'")

    # Lean module reference sanity check in REVIEW.md
    if (d / "REVIEW.md").is_file():
        rev = (d / "REVIEW.md").read_text(encoding="utf-8")
        for mod in sorted(set(re.findall(r"\b(InfoTheory\.(?:PaperProofs|Solutions)\.[A-Z][A-Za-z0-9_]*)\b", rev))):
            rel_lean = LEAN_DIR / (mod.replace(".", "/") + ".lean")
            if not rel_lean.is_file():
                # Could be a directory/Support prefix or renamed; only flag top-level module misses if dir also absent
                if not (LEAN_DIR / mod.replace(".", "/")).is_dir():
                    errs.append(f"REVIEW.md references missing Lean module {mod} ({rel_lean.relative_to(ROOT)})")

    # Optional tectonic compilation check
    if do_compile:
        r = subprocess.run(["tectonic", "-X", "compile", "main.tex"], cwd=d, capture_output=True, text=True)
        out = r.stdout + "\n" + r.stderr
        bad = [l.strip() for l in out.splitlines()
               if re.search(r"(^error|undefined|Overfull|hyperref.*Warning|Token not allowed)", l, re.I)]
        for junk in ("main.log", "main.aux", "main.blg", "main.out"):
            (d / junk).unlink(missing_ok=True)
        if r.returncode != 0:
            errs.append(f"tectonic compile failed (exit {r.returncode})")
        for b in bad[:5]:
            errs.append(f"LaTeX warning/error: {b}")

    return errs


def main() -> int:
    ap = argparse.ArgumentParser(description="Validate manuscripts in paper/*/")
    ap.add_argument("--compile", nargs="*", default=None,
                    help="Compile papers with tectonic (all if no slugs given, else only listed slugs)")
    ap.add_argument("--strict-bib", action="store_true",
                    help="Treat uncited BibTeX entries as hard errors (default: warning)")
    args = ap.parse_args()

    # Always run date-stamp check first
    rc_date = subprocess.run([sys.executable, str(ROOT / "scripts" / "stamp_paper_dates.py"), "--check"]).returncode

    compile_all = args.compile is not None and len(args.compile) == 0
    compile_set = set(args.compile) if args.compile else set()

    hard_errors = 0
    warnings = 0
    if rc_date != 0:
        hard_errors += 1

    dirs = sorted(d for d in PAPER_DIR.iterdir() if d.is_dir())
    for d in dirs:
        do_compile = compile_all or (d.name in compile_set)
        errs = check_paper(d, do_compile=do_compile)
        real_errs = []
        warn_list = []
        for e in errs:
            if e.startswith("uncited BibTeX") and not args.strict_bib:
                warn_list.append(e)
            elif e.startswith("REVIEW.md references missing Lean module"):
                warn_list.append(e)
            else:
                real_errs.append(e)
        if real_errs:
            hard_errors += len(real_errs)
            print(f"FAIL  {d.name}:")
            for e in real_errs:
                print(f"        - {e}")
        if warn_list:
            warnings += len(warn_list)
            for w in warn_list:
                print(f"WARN  {d.name}: {w}")

    print(f"\nChecked {len(dirs)} manuscripts: {hard_errors} error(s), {warnings} warning(s).")
    return 1 if hard_errors else 0


if __name__ == "__main__":
    sys.exit(main())
