# Lean 4 Verification Archive — The Incompatibility of Quantum and Gravitational Formalisms

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

Self-contained formal verification of the finite algebraic irreconcilability obstructions and mode-resolved operational regime bifurcation (`18` audited theorems, `0` custom axioms):
- `AQFTDiffObstruction.lean`: Closed-bulk Wheeler–DeWitt freeze via inductive all-orders polynomial evolution (`wdw_polynomial_evolution_freeze`) and `2 x 2` Heisenberg commutator-algebra freeze (`∀ k, [H^k, O] = 0`, Theorem 1 Conditions 1 & 3), algebraic AQFT–diffeomorphism center obstruction (any local diffeomorphism-invariant observable in a spacelike-movable region lies strictly in the center `Z(A(U))`, Theorem 1 Conditions 1 & 2), causal-cone superposition obstruction (`causal_cone_superposition_obstruction`), and exact semiclassical mean-field inequality proving `<G(g)> > G(<g>)` strictly on any macroscopic superposition of distinct geometries `g1 != g2` (Obstruction 3).
- `RegimeBifurcation.lean`: Exact rational formalization of the operational regime quadruple `(theta, bulkKappa, etaMode, actionRatio)` (§4.4.3), proof that `theta << 1` and `bulkKappa = E_pi/(M_coh c^2)` fail in BOTH directions (tiny `bulkKappa` on `D_QM` LIGO mirror and on `D_GR` Lunar Laser Ranging, yet `O(1)` `bulkKappa` on equal-mass `D_GR` binary black-hole inspiral), conjunctive mode-resolved channel separation (`isQuantumChannel` vs `isCollectiveGRChannel`, Proposition 3), mesoscopic BMV discriminating window (`bmvMesoscopicRegime`, `bmv_mesoscopic_regime_separation`), and exact deduction of zero Planck-scale Lorentz-violating dispersion (`xi_1 = xi_2 = 0` for massless photons, §8.1).
- `CheckNegative.lean`: Anti-triviality and sharpness witnesses (`N1..N3`) plus `eft_fixed_background_escape` (§3.3 / §9.1 Donoghue `O(hbar G)`) wired onto a genuine 2-region causal net (`Region := Bool`, `spacelike u v := u != v`, `Alg := M2 x M2`) with NON-VACUOUS microcausality, proving how dropping active diffeomorphism spacelike mobility admits non-commuting local observables.
- `CheckAxioms.lean`: `#print axioms` audit across every theorem (`18` theorems).

## Verification

```bash
lake build E1_V_QGCategoryError E1_V_QGCategoryError.CheckAxioms
```
