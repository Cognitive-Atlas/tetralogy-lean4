# Lean 4 Verification Archive — From Spectrum to Action: How the Heat Kernel Generates the Standard Model

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

Self-contained formal verification of the Peter–Weyl finite spectral triple algebra, `Cl(3)` heat-kernel traces, and subcritical step-well threshold:
- `GaussInt.lean`, `FiniteSMAlgebra.lean`, `PeterWeylAlgebra.lean`: Peter–Weyl truncation `C*(SU(2))_{j <= 1} = C + H + M_3(C)` (`irrep sum 1 + 4 + 9 = 14`, `real dim 2 + 4 + 18 = 24`, Casimirs `{0, 3, 8}`), exact `Cl(3)` Clifford traces (`b_2`, `a_8`), KO-dimension `6` real-structure signs `(+1, +1, -1)`, universal `32 x 32` proofs of the zero-order condition `[a, b^o] = 0`, Majorana commutativity `[D_R, a] = 0`, first-order condition `[[D_F + D_R, a], b^o] = 0`, and zero-leptoquark block structure.
- `StepWellGap.lean`: Exact step-well matching-slope sign criterion `4 xi^2 > 3` (`xi > sqrt(3)/2`), exact rational bracketing `866/1000 < sqrt(3)/2 < 867/1000`, subcritical spectral isolation `0 < M_q - eps_val`, and `3 * 32 = 96`.
- `CheckNegative.lean`: Sharpness witnesses (`N1..N3`).
- `CheckAxioms.lean`: `#print axioms` audit across every public theorem.

## Verification

```bash
lake build E2_V_EmergentLagrangian E2_V_EmergentLagrangian.CheckAxioms
```
