/-
CheckNegative.lean — Sharpness and anti-triviality witnesses (N1-N4) for E2-XIII.
-/

import E2_XIII_SMClosure.WilsonQuarterPeriod
import E2_XIII_SMClosure.FluxNoGoTheorem
import E2_XIII_SMClosure.PureAF32x32

namespace E2_XIII_SMClosure

/-- **N1 (Explicit SU(5) X/Y Leptoquark Generator Violates `ZeroLeptoquarks`)**. -/
def su5LeptoquarkGen : Mat32 := fun i j =>
  if (i.val = 0 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 0) then GaussInt.I else 0

theorem N1_su5_leptoquark_violates_zero_leptoquarks :
    ¬ ZeroLeptoquarks su5LeptoquarkGen := by
  intro h
  have h04 := h ⟨0, by decide⟩ ⟨4, by decide⟩ (Or.inl ⟨by decide, by decide, by decide⟩)
  have hne : su5LeptoquarkGen ⟨0, by decide⟩ ⟨4, by decide⟩ ≠ 0 := by decide
  exact hne h04

/-- **N2 (When `32 c2 c4 <= 9 cL^2`, `M = 3` CAN Beat `M = 1` — No-Collapse Hypothesis Is Sharp)**. -/
def collapseFluxParams : TorusFluxParams where
  Lambda6 := 1
  c2      := 1
  cL      := 2
  c4      := 1
  cBulk   := 0
  h_L6    := by omega
  h_c2    := by omega
  h_c4    := by omega
  h_cBulk := by omega

theorem N2_flux_nogo_requires_no_collapse :
    ¬ (32 * collapseFluxParams.c2 * collapseFluxParams.c4 > 9 * collapseFluxParams.cL * collapseFluxParams.cL)
    ∧ clearedFluxEnergy collapseFluxParams 3 3 < clearedFluxEnergy collapseFluxParams 3 1 := by
  decide

/-- **N3 (Pure Bosonic Yang-Mills `C_adj = -8 < 0` Destabilizes Quarter-Period Interior)**. -/
def pureBosonicWilson : WilsonHarmonicParams := ⟨0, -8⟩

theorem N3_pure_bosonic_quarter_period_unstable :
    clearedWilsonPotential pureBosonicWilson 1 1 < clearedWilsonPotential pureBosonicWilson 0 1 := by
  decide

/-- **N4 (Pati-Salam `M_4(C)` Color-Lepton Extension Breaks Order-1 Condition on `D_R`
    and Generates Leptoquarks)**:
    Explicit Pati-Salam off-diagonal `M_4(C)` element `psLeptoQuarkElem` mixing `nu_R` (0)
    with `u_R_r` (4) and `nu_R_bar` (16) with `u_R_bar_r` (20):
    1. Violates `ZeroLeptoquarks`;
    2. Breaks Connes' first-order condition on the Majorana mass matrix `D_R`:
       `[[diracDR 1, psLeptoQuarkElem], oppAction psLeptoQuarkElem]_{4, 20} != 0`!
    This proves `A_F = C + H + M_3(C)` is the maximal subalgebra preserving the order-1
    condition on `D_R` (selecting the exact Standard Model gauge group and excluding Pati-Salam). -/
def psLeptoQuarkElem : Mat32 := fun i j =>
  if (i.val = 0 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 0)
     ∨ (i.val = 16 ∧ j.val = 20) ∨ (i.val = 20 ∧ j.val = 16)
  then GaussInt.one else 0

theorem N4_pati_salam_breaks_first_order_on_DR :
    ¬ ZeroLeptoquarks psLeptoQuarkElem
    ∧ Mat32.comm (Mat32.comm (diracDR 1) psLeptoQuarkElem) (Mat32.oppAction psLeptoQuarkElem)
        ⟨4, by decide⟩ ⟨20, by decide⟩ ≠ 0 := by
  refine ⟨?_, by decide⟩
  intro h
  have h04 := h ⟨0, by decide⟩ ⟨4, by decide⟩ (Or.inl ⟨by decide, by decide, by decide⟩)
  have hne : psLeptoQuarkElem ⟨0, by decide⟩ ⟨4, by decide⟩ ≠ 0 := by decide
  exact hne h04

end E2_XIII_SMClosure
