#!/usr/bin/env python3
"""Clean-room verifier and packager for the COMPLETE E2_Emergence Programme (14/14 0-Mathlib pieces, Puzzle v2)."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
import time
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ARTICLES_DIR = ROOT / "articles"
PROGRAM_DIR = ROOT / "program"
DIST_DIR = ROOT / "dist"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

ARTICLE_PACKAGES = [
    ("E2_0_StructuralStabilization", 14),
    ("E2_I_SpectralEmergence", 14),
    ("E2_II_EmergentChirality", 12),
    ("E2_III_BaryonObservables", 11),
    ("E2_IV_SelfConsistency", 10),
    ("E2_V_EmergentLagrangian", 13),
    ("E2_VII_NucleonIdentity", 11),
    ("E2_VIII_SpectralTruncation", 10),
    ("E2_IX_YMUnification", 20),
    ("E2_X_MultiBaryon", 39),
    ("E2_XI_NuclearStructure", 47),
    ("E2_XII_UnifiedAtom", 22),
    ("E2_XIII_SMClosure", 30),
    ("E2_XIV_FlavorHopfUnification", 37),
]

BLINDED_FORBIDDEN_TOKENS = [
    "dechery",
    "déchery",
    "fabien",
    "dech",
    "0009-0004",
    "cognitive atlas",
    "cognitive-atlas",
    "foundation programme",
    "emergence programme",
    "hal-05",
    "hal.science",
    "companion",
]


def strip_lean_comments(text: str) -> str:
    """Remove arbitrarily nested Lean block comments `/- ... -/` and line comments `-- ...`."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and i + 1 < n and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if i + 1 < n and text[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and i + 1 < n and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(text[i])
        elif text[i] == "\n":
            out.append("\n")
        i += 1
    return "".join(out)



def collect_package_files(pkg_dir: Path) -> list[Path]:
    files: list[Path] = []
    for rel in ["lean-toolchain", "lakefile.toml", "README.md"]:
        p = pkg_dir / rel
        if not p.is_file():
            raise FileNotFoundError(f"Missing required file: {p}")
        files.append(p)
    for lean_file in sorted(pkg_dir.rglob("*.lean")):
        if ".lake" in lean_file.parts or "dist" in lean_file.parts:
            continue
        files.append(lean_file)
    return files


def count_nonblank_lines(files: list[Path]) -> int:
    return sum(
        1 for p in files if p.suffix == ".lean"
        for line in p.read_text(encoding="utf-8").splitlines() if line.strip()
    )


def static_audit_package(pkg_name: str, files: list[Path], is_article: bool, blinded: bool) -> None:
    other_articles = {name for name, _ in ARTICLE_PACKAGES if name != pkg_name}
    for p in files:
        txt = p.read_text(encoding="utf-8")
        if blinded and is_article:
            low = txt.lower()
            for tok in BLINDED_FORBIDDEN_TOKENS:
                if tok in low:
                    raise RuntimeError(f"[BLINDED FAIL] Found forbidden token '{tok}' in {p}")
        if p.suffix != ".lean":
            continue
        code = strip_lean_comments(txt)
        for lineno, line in enumerate(code.splitlines(), 1):
            if re.search(r"\bsorry\b", line):
                raise RuntimeError(f"[{pkg_name}] Found `sorry` in {p.name}:{lineno}: {line}")
            if re.search(r"^\s*(?:private\s+|protected\s+)?axiom\b", line):
                raise RuntimeError(f"[{pkg_name}] Found custom `axiom` in {p.name}:{lineno}: {line}")
            if re.search(r"\bnative_decide\b", line):
                raise RuntimeError(f"[{pkg_name}] Found `native_decide` in {p.name}:{lineno}: {line}")
            if is_article and re.match(r"^\s*import\s+", line):
                for forb in ("Mathlib", "CoreInterfaces", "E2_Emergence", "E1_", "Pilot_"):
                    if forb in line:
                        raise RuntimeError(f"[{pkg_name}] Forbidden import in {p.name}:{lineno}: {line}")
                for other in other_articles:
                    if other in line:
                        raise RuntimeError(f"[{pkg_name}] Cross-article import '{other}' in {p.name}:{lineno}: {line}")


def parse_axiom_audit(out: str) -> list[tuple[str, set[str]]]:
    pattern = re.compile(
        r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|(does not depend on any axioms))",
        flags=re.DOTALL,
    )
    results: list[tuple[str, set[str]]] = []
    for m in pattern.finditer(out):
        thm = m.group(1).strip()
        axioms = set() if m.group(3) else {t.strip() for t in m.group(2).split(",") if t.strip()}
        results.append((thm, axioms))
    return results


def run_build_and_audit(cwd: Path, pkg_name: str, min_theorems: int, label: str) -> dict:
    t0 = time.perf_counter()
    proc = subprocess.run(
        ["lake", "build", pkg_name, f"{pkg_name}.CheckAxioms"],
        cwd=str(cwd), capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    elapsed = round(time.perf_counter() - t0, 2)
    out = proc.stdout + "\n" + proc.stderr
    if proc.returncode != 0:
        print(out)
        raise RuntimeError(f"[{label}] lake build failed (exit {proc.returncode})")
    warnings = [l for l in out.splitlines() if "warning:" in l.lower()]
    if warnings:
        print("\n".join(warnings))
        raise RuntimeError(f"[{label}] Unexpected compiler warnings ({len(warnings)})")
    audited = parse_axiom_audit(out)
    if len(audited) < min_theorems:
        print(out)
        raise RuntimeError(f"[{label}] Expected >= {min_theorems} axiom audit lines, got {len(audited)}")
    for thm, used in audited:
        bad = used - ALLOWED_AXIOMS
        if bad:
            raise RuntimeError(f"[{label}] Forbidden axioms {bad} in '{thm}'")
    neg_count = sum(1 for thm, _ in audited if ".N" in thm)
    return {
        "theorems_audited": len(audited),
        "zero_axiom_theorems": sum(1 for _, ax in audited if not ax),
        "negative_controls": neg_count,
        "elapsed_sec": elapsed,
        "warnings": 0,
        "custom_axioms": 0,
    }


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description="Clean-room audit and ZIP packager for E2_Emergence.")
    parser.add_argument("--blinded", action="store_true",
                        help="Audit zero author-identifying metadata and emit uniform Lean4_<Pkg>.zip archives.")
    args = parser.parse_args()

    DIST_DIR.mkdir(parents=True, exist_ok=True)
    report: dict = {"toolchain": "leanprover/lean4:v4.36.0-rc2", "blinded_verified": args.blinded, "articles": {}, "program": {}}
    print(f"=== E2 Emergence Programme (14/14 0-Mathlib) Clean-Room Audit (blinded={args.blinded}) ===\n")

    tot_lean = tot_nb = tot_thms = tot_pure = 0
    for pkg_name, min_thms in ARTICLE_PACKAGES:
        pkg_dir = ARTICLES_DIR / pkg_name
        files = collect_package_files(pkg_dir)
        lean_files = [f for f in files if f.suffix == ".lean"]
        nb_lines = count_nonblank_lines(files)
        static_audit_package(pkg_name, files, is_article=True, blinded=args.blinded)

        zip_name = f"Lean4_{pkg_name}.zip"
        zip_path = DIST_DIR / zip_name
        with zipfile.ZipFile(zip_path, "w", compression=zipfile.ZIP_DEFLATED) as zf:
            for f in files:
                zf.write(f, arcname=f.relative_to(pkg_dir).as_posix())
        digest = sha256_file(zip_path)

        with tempfile.TemporaryDirectory(prefix=f"verify_{pkg_name}_") as tmp:
            tmp_path = Path(tmp)
            with zipfile.ZipFile(zip_path, "r") as zf:
                zf.extractall(tmp_path)
            stats = run_build_and_audit(tmp_path, pkg_name, min_thms, f"cleanroom:{pkg_name}")

        tot_lean += len(lean_files)
        tot_nb += nb_lines
        tot_thms += stats["theorems_audited"]
        tot_pure += stats["zero_axiom_theorems"]
        report["articles"][pkg_name] = {
            "lean_modules": len(lean_files), "zip_entries": len(files),
            "nonblank_lean_lines": nb_lines, "zip_name": zip_name,
            "zip_bytes": zip_path.stat().st_size, "sha256": digest,
            "blinded_clean": args.blinded, **stats,
        }
        print(f"[PASS] {pkg_name:30s} | {len(lean_files)} .lean | {nb_lines:4d} L | {stats['theorems_audited']:2d} thms ({stats['zero_axiom_theorems']:2d} pure) | {stats['elapsed_sec']:5.2f}s | {zip_name} ({zip_path.stat().st_size} B, sha256={digest[:12]}...)")

    prog_files = collect_package_files(PROGRAM_DIR)
    prog_lean = [f for f in prog_files if f.suffix == ".lean"]
    prog_nb = count_nonblank_lines(prog_files)
    static_audit_package("E2_Emergence", prog_files, is_article=False, blinded=False)
    chk_olean = PROGRAM_DIR / ".lake/build/lib/lean/E2_Emergence/CheckAxioms.olean"
    if chk_olean.exists():
        chk_olean.unlink()
    prog_stats = run_build_and_audit(PROGRAM_DIR, "E2_Emergence", 16, "program:E2_Emergence")
    report["program"] = {"lean_modules": len(prog_lean), "nonblank_lean_lines": prog_nb, **prog_stats}
    print(f"\n[PASS] {'program/E2_Emergence (+E1->E2)':30s} | {len(prog_lean):2d} .lean | {prog_nb:4d} L | {prog_stats['theorems_audited']:2d} audited bridges/master | {prog_stats['elapsed_sec']:5.2f}s")

    report["totals"] = {
        "article_packages": len(ARTICLE_PACKAGES), "article_lean_modules": tot_lean,
        "article_nonblank_lines": tot_nb, "article_theorems_audited": tot_thms,
        "article_zero_axiom_theorems": tot_pure, "program_lean_modules": len(prog_lean),
        "program_nonblank_lines": prog_nb, "program_audited": prog_stats["theorems_audited"],
        "grand_total_lean_modules": tot_lean + len(prog_lean),
        "grand_total_nonblank_lines": tot_nb + prog_nb,
        "grand_total_audited": tot_thms + prog_stats["theorems_audited"],
    }
    manifest = DIST_DIR / "audit_report.json"
    manifest.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nALL 14 E2 STANDALONE CLEAN-ROOM BUILDS + PROGRAM PASSED! ({report['totals']['grand_total_lean_modules']} mod | {report['totals']['grand_total_nonblank_lines']} L | {report['totals']['grand_total_audited']} thms)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
