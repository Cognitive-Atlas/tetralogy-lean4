# Lean 4 Formalization — E2 Emergence Programme (Puzzle v2 Architecture, 13/13 Zero-Mathlib Articles)

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

## Architecture: 100% Standalone Article Pieces + GitHub-Only Bridges

1. **`articles/`** — Thirteen strictly self-contained Lean 4 packages covering all zero-Mathlib papers of the Emergence Programme (`E2-0`, `E2-I`, `E2-II`, `E2-III`, `E2-IV`, `E2-V`, `E2-VII`, `E2-VIII`, `E2-IX`, `E2-X`, `E2-XI`, `E2-XII`, `E2-XIII`). Each folder compiles independently with its own `lakefile.toml`, `lean-toolchain`, and `README.md`, with **zero** cross-article imports and **zero** shared `CoreInterfaces/` plumbing.
2. **`program/`** — GitHub-only assembly layer connecting all thirteen untouched article packages via seven typed intra-programme Bridges (`Bridges/Bridge_*.lean`) PLUS the verified inter-programme Tetralogy Bridge (`Bridge_E1_to_E2.lean`) connecting `E1_Foundations` to `E2_Emergence`, together with `OpenFrontiers.lean` and `Assembly.lean`.
3. **Frozen isolation for `E2-VI`** — Strictly separated from the standalone Mathlib Yang--Mills Mass Gap formalization (`E2-VI`, archived in its dedicated repository `yang-mills-mass-gap-lean4`: `61` active `.lean` modules, `11,689` non-blank lines, `232` declarations = `228 theorem + 4 lemma`, `142` executable `#print axioms`, `0 sorry`).

## Quick Verification

From the repository root (`tetralogy-lean4/`), run the full zero-Mathlib clean-room verification suite:

```bash
python3 verify_all.py
```

Or build any single standalone article package directly, e.g.:

```bash
cd articles/E2_XIII_SMClosure
lake build E2_XIII_SMClosure E2_XIII_SMClosure.CheckAxioms
```
