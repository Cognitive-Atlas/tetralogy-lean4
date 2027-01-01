# Lean 4 Verification Archive — Structural Stability and Nonlinear Dynamics

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

Self-contained formal verification of the finite algebraic, virial, rational-scaled dispersive, and UV-boundedness skeletons (`27` audited theorems, `0` custom axioms):
- `RAGEDispersion.lean`: Discrete rational-scaled (`E(t)/D` with explicit denominator `D > 0`) dispersive decay no-go (`E(t)(1+t)^d <= C*D`), RAGE Cesaro vanishing contradiction with uniform localization, comoving inertial-frame ball containment, and quantum center-of-mass dispersive decay vs. bound relative-coordinate separation (`cm_vs_relative_dispersion_separation`, holding even at `v_CM = 0`, Theorem 1 & §2.3).
- `DerrickVirial.lean`: Exact Derrick–Hobart virial theorem in `d = 3` (no pure scalar solitons, exact Skyrme balance `E4 = E2 + 3 E0`, `d >= 5` obstruction, indefinite Dirac/Soler evasion, and equivalence with von Laue pressure balance `S_1 = 0`).
- `DynamicalLedger.lean`: Constrained Abductive Warrant (`AW1–AW4`), complete 10-class x 5-filter elimination ledger aligned 1-to-1 with Tables 3–4 and Theorem 2 (`FullLedgerClass`, explicit `F1` RAGE/Derrick/3D-NLS supercritical blowup, `F2` spinor/FR rank, `F3` Lorentz covariance, `F4` Gisin–Polchinski mixed-state screening compatibility `satisfiesF4Screening`, `F5` relativistic CPT conjugation preserving CPT validity for gauge monopoles while separating them transparently via Theorem 2's `nonGaugeMatterPremise` scope, plus UV lower-boundedness for `F_sat` and exact cubic sum-of-squares proof of the sharp octic Soler threshold `g8* = 2 g^3 / (27 m0^2)`).
- `CheckNegative.lean`: Anti-triviality and sharpness witnesses (`N1..N5`), including exact sharpness of `g8*` (`N4`) and non-vacuity of Filter F4 against descriptive-level quadratic nonlinearity (`N5_descriptive_nonlinearity_violates_F4`).
- `CheckAxioms.lean`: `#print axioms` audit across every theorem (`27` theorems).

## Verification

```bash
lake build E1_II_StructuralStability E1_II_StructuralStability.CheckAxioms
```
