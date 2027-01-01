# Lean 4 Verification Archive — The Objectivity Triad

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

Self-contained formal verification of the finite algebraic and structural core of *The Objectivity Triad* (`26` audited theorems, `0` custom axioms):
- `BellCHSH.lean`: Exact Bell–CHSH inequality (`|S_CHSH| <= 2 W D^2`) for finite local factorizable, measurement-independent ontological models and Tsirelson-regime refutation of CT1.
- `PeresMerminKS.lean`: Algebraic Kochen–Specker no-go theorem via the 3x3 Peres–Mermin magic square.
- `PBRCore.lean`: Exact Pusey–Barrett–Rudolph disjoint-support proof on `{|0>, |+>}` under Preparation Independence (PIP), including explicit derivation from a factorized product-measure model `ProductPrepModel` (`pbr_from_factorized_product_measure`).
- `TriadAndPsi.lean`: Strict 4-axis mutual independence of `(NSP, RIP, MOP, O-Selection)` cleanly separating branch-level MOP (`SatisfiesMOP`) from single-record ontological parsimony (`SatisfiesOSelection`, matching Remark 8 and Remark 12) via five concrete finite models with non-identity symmetry actions and `LocalOntologicalModel` Bell-CHSH wiring (`modelEverettBranching` obeys `NSP ∧ RIP ∧ MOP ∧ ¬OSelection`, `modelNoMOP` refutes `MOP`), Manifestation Robustness Lemma (Lemma 1: disjoint symmetry-invariant manifested fibers `[phi]_l` + LHV non-realizability), and compatibility of `psi`-onticity with many-to-one forward readout `Pi_rec` (Propositions 6–7).
- `CheckNegative.lean`: Sharpness and anti-triviality witnesses (`N1..N3`), including explicit evasion of PBR when PIP is dropped.
- `CheckAxioms.lean`: `#print axioms` audit across every theorem (`26` theorems).

## Verification

```bash
lake build E1_I_ObjectivityTriad E1_I_ObjectivityTriad.CheckAxioms
```
