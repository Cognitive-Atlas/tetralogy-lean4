# Lean 4 Verification Archive — Peter--Weyl Gauge Matching, Proton Stability, and Flavor Bounds from Nonlinear SU(2) Yang--Mills

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

100% self-contained formal verification of the algebraic and variational Standard Model gauge-matching, stability, and flavor-bound theorems (zero external dependencies, zero shared `CoreInterfaces/`):
- `GaussInt.lean`, `FiniteSMAlgebra.lean`, `CanonicalAFContract.lean`: Exact `Z[i]` `32 x 32` finite SM algebra representation `A_F = C + H + M_3(C)`, KO-dimension `6` signs `(+1, +1, -1)`, universal proofs of `[a, b^o] = 0` (`pure_AF_zero_order`), `[D_R, a] = 0` (`pure_AF_DR_commutes`), `[[D_F + D_R, a], b^o] = 0` (`pure_AF_first_order`), and autonomous concrete instance `canonicalFiniteSMContract`.
- `PureAF32x32.lean`: Unconditional zero-leptoquark gauge protection (`Gamma_{dim6}^p = 0`), **exact rank `= 12`** SM gauge bosons (both linear independence `>= 12` AND exact spanning of every skew-Hermitian unimodular element `6(A - A^o) = smGaugeLinComb c`, `<= 12`), exact `16` SM hypercharges (`Tr_{16}(6Y) = 0`, `Tr_{16}((6Y)^2) = 120`, Peter–Weyl `9/10 + 1/10`), and **exact rank `= 4`** Hermitian Higgs doublet (both linear independence `>= 4` AND exact spanning of every right-projected fluctuation `<= 4`) with zero leptoquark mixing.
- `WilsonQuarterPeriod.lean`, `FluxNoGoTheorem.lean`, `MagnetizedTorus.lean`: Exact quarter-period Wilson stabilization (`C_adj > 0`) vs. bosonic instability (`C_adj < 0`), and exact three-regime homogeneous one-loop flux classification (Regime I `M = 1` dominance for `32 c_2 c_4 > 9 c_L^2`, Regime II runaway, and Regime IIIb global `M* = 3` counterexample `CE2` certified over all `M >= 0` and all rational areas `p/q > 0`).
- `CheckNegative.lean`: Anti-vacuity witnesses (`N1..N4`, including `N4_pati_salam_breaks_first_order_on_DR` proving Pati–Salam `M_4(C)` breaks order-1 on `D_R`).
- `CheckAxioms.lean`: `#print axioms` audit across all 30 public theorems and controls (67 total declarations across all 10 modules including `GaussInt` lemmas).

## Verification

```bash
lake build E2_XIII_SMClosure E2_XIII_SMClosure.CheckAxioms
```
