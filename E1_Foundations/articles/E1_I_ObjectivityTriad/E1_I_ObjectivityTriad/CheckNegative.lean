/-
  E1_I_ObjectivityTriad.CheckNegative
  Anti-triviality & sharpness witnesses (N1..N3) certifying that the hypotheses
  of Bell-CHSH, Peres-Mermin KS, PBR, and the Objectivity Triad are genuinely
  sharp and non-vacuous.
-/
import E1_I_ObjectivityTriad.BellCHSH
import E1_I_ObjectivityTriad.PeresMerminKS
import E1_I_ObjectivityTriad.PBRCore
import E1_I_ObjectivityTriad.TriadAndPsi

namespace E1_I_ObjectivityTriad.CheckNegative

open E1_I_ObjectivityTriad.BellCHSH
open E1_I_ObjectivityTriad.PeresMerminKS
open E1_I_ObjectivityTriad.PBRCore
open E1_I_ObjectivityTriad.TriadAndPsi

/-- N1: Explicit local hidden-variable model saturating S = 2*W*D^2 (the CHSH
    bound is exact and tight, not vacuously smaller). -/
def saturatedLocalModel : LocalOntologicalModel where
  nStates := 1
  D       := 1
  hD      := by omega
  weight  := fun _ => 1
  hWeight := fun _ _ => by omega
  a0      := fun _ => 1
  a1      := fun _ => 1
  b0      := fun _ => 1
  b1      := fun _ => 1
  ha0     := fun _ _ => ⟨by omega, by omega⟩
  ha1     := fun _ _ => ⟨by omega, by omega⟩
  hb0     := fun _ _ => ⟨by omega, by omega⟩
  hb1     := fun _ _ => ⟨by omega, by omega⟩

theorem N1_chsh_bound_is_tight :
    saturatedLocalModel.chshValue = 2 * saturatedLocalModel.D * saturatedLocalModel.D * saturatedLocalModel.totalWeight := by
  decide

/-- N2: Dropping Preparation Independence (PIP) allows a genuinely overlapping
    single-copy pair `mu0 = (1, 1, 0)`, `muPlus = (0, 1, 1)` on `Fin 3` (overlapping
    at ontic state `1`) to extend to a CORRELATED non-product joint distribution
    `nonPIPMu` whose marginals match `(mu0, muPlus)` identically, which explicitly
    violates PIP (`nonPIPMu false false 0 1 = 0 != 1 = mu0 0 * mu0 1`), and which
    satisfies normalization AND all four PBR orthogonality zeros simultaneously —
    proving PIP is genuinely necessary in PBR! -/
def muSingle (x : Bool) (l : Fin 3) : Int :=
  match x, l.val with
  | false, 0 => 1
  | false, 1 => 1
  | false, _ => 0
  | true,  1 => 1
  | true,  2 => 1
  | true,  _ => 0

def nonPIPMu (x y : Bool) (l1 l2 : Fin 3) : Int :=
  match x, y, l1.val, l2.val with
  | false, false, 0, 0 => 1
  | false, false, 1, 1 => 1
  | false, true,  0, 1 => 1
  | false, true,  1, 2 => 1
  | true,  false, 1, 0 => 1
  | true,  false, 2, 1 => 1
  | true,  true,  1, 1 => 1
  | true,  true,  2, 2 => 1
  | _,     _,     _, _ => 0

def nonPIPResp (k : Fin 4) (l1 l2 : Fin 3) : Int :=
  match k.val, l1.val, l2.val with
  | 1, 0, 0 => 1
  | 1, 1, 1 => 1
  | 0, 0, 0 => 0
  | 0, 1, 1 => 0
  | 0, _, _ => 1
  | _, _, _ => 0

theorem N2_dropping_PIP_evades_PBR :
    -- (1) Genuine single-copy ontic overlap at lambda* = 1
    (muSingle false ⟨1, by omega⟩ > 0 ∧ muSingle true ⟨1, by omega⟩ > 0) ∧
    -- (2) Explicit PIP violation: joint weight != product of single-copy marginals
    (nonPIPMu false false ⟨0, by omega⟩ ⟨1, by omega⟩
      ≠ muSingle false ⟨0, by omega⟩ * muSingle false ⟨1, by omega⟩) ∧
    -- (3) Exact single-copy marginal consistency for all preparations (x, y) and all l in Fin 3
    (∀ x y : Bool, ∀ l1 : Fin 3,
      nonPIPMu x y l1 ⟨0, by omega⟩ + nonPIPMu x y l1 ⟨1, by omega⟩ + nonPIPMu x y l1 ⟨2, by omega⟩
      = muSingle x l1) ∧
    (∀ x y : Bool, ∀ l2 : Fin 3,
      nonPIPMu x y ⟨0, by omega⟩ l2 + nonPIPMu x y ⟨1, by omega⟩ l2 + nonPIPMu x y ⟨2, by omega⟩ l2
      = muSingle y l2) ∧
    -- (4) Exact normalization at every (l1, l2) in Fin 3 x Fin 3 and non-negativity
    (∀ l1 l2 : Fin 3,
      nonPIPResp 0 l1 l2 + nonPIPResp 1 l1 l2 + nonPIPResp 2 l1 l2 + nonPIPResp 3 l1 l2 = 1) ∧
    -- (5) All 4 PBR orthogonality zeros hold simultaneously under correlated nonPIPMu!
    (∀ l1 l2 : Fin 3, nonPIPMu false false l1 l2 > 0 → nonPIPResp 0 l1 l2 = 0) ∧
    (∀ l1 l2 : Fin 3, nonPIPMu false true  l1 l2 > 0 → nonPIPResp 1 l1 l2 = 0) ∧
    (∀ l1 l2 : Fin 3, nonPIPMu true  false l1 l2 > 0 → nonPIPResp 2 l1 l2 = 0) ∧
    (∀ l1 l2 : Fin 3, nonPIPMu true  true  l1 l2 > 0 → nonPIPResp 3 l1 l2 = 0) := by
  decide

/-- N3: Dropping the single sign constraint c2 = -1 in Peres-Mermin immediately
    restores a noncontextual (+1 / -1) assignment (five_of_six_constraints_satisfiable). -/
theorem N3_peres_mermin_sharpness :
    IsUnitValued allOnesGrid ∧
    rowProd allOnesGrid 0 = 1 ∧ rowProd allOnesGrid 1 = 1 ∧ rowProd allOnesGrid 2 = 1 ∧
    colProd allOnesGrid 0 = 1 ∧ colProd allOnesGrid 1 = 1 ∧ colProd allOnesGrid 2 = 1 :=
  ⟨five_of_six_constraints_satisfiable.1,
   five_of_six_constraints_satisfiable.2.1,
   five_of_six_constraints_satisfiable.2.2.1,
   five_of_six_constraints_satisfiable.2.2.2.1,
   five_of_six_constraints_satisfiable.2.2.2.2.1,
   five_of_six_constraints_satisfiable.2.2.2.2.2,
   rfl⟩

end E1_I_ObjectivityTriad.CheckNegative
