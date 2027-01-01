# Lean 4 Formalization — E1 Foundation Programme (Puzzle v2 Architecture)

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

## Architecture: 100% Standalone Article Pieces + Programme Bridges

1. **`articles/`** — Six strictly self-contained Lean 4 packages (`E1-I` through `E1-VI`). Each folder compiles independently with its own `lakefile.toml`, `lean-toolchain`, and `README.md`, with **zero** cross-article imports and **zero** shared `CoreInterfaces/` plumbing. Each package exports directly to a standalone journal-ready `.zip` archive (with `--blinded` clean-room variant for double/triple-blind peer-reviewed venues).
   - `articles/E1_I_ObjectivityTriad/` (`7` `.lean`, `26` audited theorems)
   - `articles/E1_II_StructuralStability/` (`6` `.lean`, `27` audited theorems)
   - `articles/E1_III_ProbeAxioms/` (`6` `.lean`, `31` audited theorems)
   - `articles/E1_IV_Screening/` (`5` `.lean`, `24` audited theorems)
   - `articles/E1_V_QGCategoryError/` (`5` `.lean`, `18` audited theorems)
   - `articles/E1_VI_DoubleSolution/` (`5` `.lean`, `21` audited theorems)
2. **`program/`** — Programme-level cumulative assembly layer linking the six untouched article packages via three typed-adapter Bridges (`Bridge_E1I_to_E1III`, `Bridge_E1III_to_E1IV`, `Bridge_E1II_III_to_E1VI`), two Cartesian assembly witnesses (`Bridge_E1I_to_E1II`, `Bridge_E1III_to_E1V`), and a master certificate (`Assembly.lean`) (`9` `.lean`, `6` audited scientific declarations), plus a non-theorem metadata registry (`OpenFrontiers.lean`, excluded from scientific theorem counts).

## Quick Verification

From the repository root (`tetralogy-lean4/`), run the full zero-Mathlib clean-room verification suite:

```bash
python3 verify_all.py
```

Or build and audit any single standalone article package directly (e.g. `E1_VI_DoubleSolution`):

```bash
cd articles/E1_VI_DoubleSolution
lake build E1_VI_DoubleSolution E1_VI_DoubleSolution.CheckAxioms
```
