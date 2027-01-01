# Lean 4 Verification Archive — Self-consistency of the chiral soliton: the heat kernel constrains the Lagrangian

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

*Scope note*: Numerical spline inversions, Anderson fixed-point iterations, and dimensionless Fréchet SVD evaluations belong to reproducible Python verification; this Lean 4 package certifies strictly exact algebraic theorems.

## Verified Results
1. **Gasymov–Levitan–Dirac Canonical System (§3.1, Eqs. 3.1–3.2)**: Exact symplectic identities `J^T = -J`, `J^2 = -I_2`; exact symmetry `Q^T = Q`, tracelessness `Tr(Q) = 0`, and involution `Q^2 = (c^2 + (s + k)^2) I_2`, specializing on the chiral circle `c^2 + s^2 = M_q^2` (`k = 0`) to `Q^2 = M_q^2 I_2`.
2. **Softmax Uniform-Shift Gauge Symmetry & Dimensionless Scale Invariance (§4.1)**: Any linear functional invariant under uniform shifts `p -> p + c * 1` annihilates `1`, and nonzero unit rescaling (`eps_val / M_q`) preserves the exact kernel (proving raw MeV condition-number inflation is a unit artifact).
3. **Local Closed-Ball Contraction Fixed-Point Uniqueness (§5.1)**: Uniqueness inside a local basin `B(F*, R)` without assuming global contraction (matching local Anderson convergence around the pure-CQSM fixed point).
4. **Anti-Vacuity Negative Controls (`N1..N3`)**.

## Verification

```bash
lake build E2_IV_SelfConsistency E2_IV_SelfConsistency.CheckAxioms
```
