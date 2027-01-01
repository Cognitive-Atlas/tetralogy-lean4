#!/usr/bin/env python3
"""Reproducible clean-room verification script for `tetralogy-lean4` (Release v1.1 — E1 + E2 Core).

Verifies both zero-Mathlib Tier-A repositories covering 20/21 core articles of E1 and E2:
  - E1_Foundations (6 standalone articles + program/)
  - E2_Emergence   (14 standalone articles E2-0..V, VII..XIV + program/ incl. Bridge_E1_to_E2 & Bridge_E2XIII_to_E2XIV)

(Tier-B E2-VI-A `SpectralGap` with Mathlib is maintained as a single frozen canonical source in
`Cognitive-Atlas/yang-mills-mass-gap-lean4`.)
"""
from __future__ import annotations

import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

E1_ARTICLES = [
    ("E1_I_ObjectivityTriad", 26),
    ("E1_II_StructuralStability", 27),
    ("E1_III_ProbeAxioms", 31),
    ("E1_IV_Screening", 24),
    ("E1_V_QGCategoryError", 18),
    ("E1_VI_DoubleSolution", 21),
]

E2_ARTICLES = [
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

PROGRAM_LAYERS = [
    ("E1_Foundations", 6),
    ("E2_Emergence", 16),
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


def static_audit(pkg_dir: Path, pkg_name: str, is_article: bool) -> tuple[int, int]:
    lean_files = [p for p in sorted(pkg_dir.rglob("*.lean")) if ".lake" not in p.parts]
    nb_lines = 0
    for p in lean_files:
        raw = p.read_text(encoding="utf-8")
        nb_lines += sum(1 for l in raw.splitlines() if l.strip())
        code = strip_lean_comments(raw)
        for lineno, line in enumerate(code.splitlines(), 1):
            if re.search(r"\bsorry\b", line):
                raise RuntimeError(f"[{pkg_name}] `sorry` in {p.name}:{lineno}")
            if re.search(r"^\s*(?:private\s+|protected\s+)?axiom\b", line):
                raise RuntimeError(f"[{pkg_name}] custom `axiom` in {p.name}:{lineno}")
            if re.search(r"\bnative_decide\b", line):
                raise RuntimeError(f"[{pkg_name}] `native_decide` in {p.name}:{lineno}")
            if is_article and re.match(r"^\s*import\s+", line):
                for forb in ("Mathlib", "CoreInterfaces", "E1_Foundations", "E2_Emergence"):
                    if forb in line:
                        raise RuntimeError(f"[{pkg_name}] forbidden import in {p.name}:{lineno}: {line}")
    return len(lean_files), nb_lines


def parse_axioms(out: str) -> list[tuple[str, set[str]]]:
    pat = re.compile(
        r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|(does not depend on any axioms))",
        flags=re.DOTALL,
    )
    return [
        (m.group(1).strip(), set() if m.group(3) else {t.strip() for t in m.group(2).split(",") if t.strip()})
        for m in pat.finditer(out)
    ]


def build_and_audit_checkaxioms(pkg_dir: Path, pkg_name: str, min_thms: int) -> tuple[int, int, float]:
    chk_olean = pkg_dir / ".lake/build/lib/lean" / pkg_name / "CheckAxioms.olean"
    if chk_olean.exists():
        chk_olean.unlink()
    t0 = time.perf_counter()
    proc = subprocess.run(
        ["lake", "build", pkg_name, f"{pkg_name}.CheckAxioms"],
        cwd=str(pkg_dir), capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    dt = round(time.perf_counter() - t0, 2)
    out = proc.stdout + "\n" + proc.stderr
    if proc.returncode != 0:
        print(out)
        raise RuntimeError(f"[{pkg_name}] lake build failed (exit {proc.returncode})")
    warns = [l for l in out.splitlines() if "warning:" in l.lower()]
    if warns:
        print("\n".join(warns))
        raise RuntimeError(f"[{pkg_name}] {len(warns)} compiler warnings")
    audited = parse_axioms(out)
    if len(audited) < min_thms:
        print(out)
        raise RuntimeError(f"[{pkg_name}] expected >= {min_thms} theorems, got {len(audited)}")
    for thm, used in audited:
        bad = used - ALLOWED_AXIOMS
        if bad:
            raise RuntimeError(f"[{pkg_name}] forbidden axioms {bad} in '{thm}'")
    pure = sum(1 for _, ax in audited if not ax)
    return len(audited), pure, dt


def main() -> int:
    t_start = time.perf_counter()
    tot_mod = tot_lines = tot_thms = tot_pure = 0
    print("=== Tetralogy Lean 4 Core Verification v1.1 (E1 + E2 Zero-Mathlib, v4.36.0-rc2) ===\n")

    for prog, items in [
        ("E1_Foundations", E1_ARTICLES),
        ("E2_Emergence", E2_ARTICLES),
    ]:
        print(f"--- {prog} standalone articles ({len(items)}) ---")
        for pkg, min_t in items:
            d = ROOT / prog / "articles" / pkg
            nm, nl = static_audit(d, pkg, is_article=True)
            nt, np, dt = build_and_audit_checkaxioms(d, pkg, min_t)
            tot_mod += nm; tot_lines += nl; tot_thms += nt; tot_pure += np
            print(f"[PASS] {pkg:32s} | {nm:2d} .lean | {nl:5d} L | {nt:3d} #ax ({np:2d} pure) | {dt:6.2f}s")
        print()

    print("--- Programme & Inter-Programme Bridge Layers (2) ---")
    for prog, min_t in PROGRAM_LAYERS:
        d = ROOT / prog / "program"
        nm, nl = static_audit(d, f"{prog}/program", is_article=False)
        nt, np, dt = build_and_audit_checkaxioms(d, prog, min_t)
        tot_mod += nm; tot_lines += nl; tot_thms += nt; tot_pure += np
        print(f"[PASS] {prog + '/program':32s} | {nm:2d} .lean | {nl:5d} L | {nt:3d} #ax ({np:2d} pure) | {dt:6.2f}s")

    dt_all = round(time.perf_counter() - t_start, 2)
    print(f"\nALL 20 STANDALONE ARTICLES + 2 PROGRAMME LAYERS PASSED!")
    print(f"TOTAL: {tot_mod} .lean files | {tot_lines:,} non-blank lines | {tot_thms} #print axioms ({tot_pure} pure 0-axiom) | 0 sorry | 0 custom axioms | {dt_all:.2f}s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
