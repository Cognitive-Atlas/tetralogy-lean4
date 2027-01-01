/-
  E1_I_ObjectivityTriad.PBRCore
  Exact formalization of the Pusey-Barrett-Rudolph (PBR, 2012) theorem (Theorem 3)
  for the two-qubit protocol on {|0>, |+>} under the Preparation Independence
  Postulate (PIP): any ontic-state overlap contradicts the four PBR orthogonality
  zeros plus probability normalization.

  Pure Lean 4 core (ZERO Mathlib, ZERO sorry, ZERO custom axioms, ZERO native_decide).
-/
namespace E1_I_ObjectivityTriad.PBRCore

/-- Ontological model for the two-copy PBR protocol on states `0` and `+`,
    expressed in exact non-negative integer probability weights (scale D > 0). -/
structure PBROntologicalModel (Lambda : Type) where
  D      : Int
  hD     : D > 0
  /-- Single-system preparation weights for |0> and |+> -/
  mu0    : Lambda → Int
  muPlus : Lambda → Int
  hMu0   : ∀ l, 0 ≤ mu0 l
  hMuP   : ∀ l, 0 ≤ muPlus l
  /-- Four PBR entangled measurement response probabilities on Lambda x Lambda -/
  resp   : Fin 4 → Lambda → Lambda → Int
  hRespNN : ∀ k l1 l2, 0 ≤ resp k l1 l2
  /-- Normalization: sum_{k=0}^3 resp k l1 l2 = D for every pair (l1, l2) -/
  hNorm  : ∀ l1 l2, resp 0 l1 l2 + resp 1 l1 l2 + resp 2 l1 l2 + resp 3 l1 l2 = D
  /-- The 4 PBR orthogonality zeros under PIP (product preparation mu_x(l1)*mu_y(l2)):
      Outcome 0 is orthogonal to |0,0>, 1 to |0,+>, 2 to |+,0>, 3 to |+,+>. -/
  zero00 : ∀ l1 l2, mu0 l1 > 0 → mu0 l2 > 0 → resp 0 l1 l2 = 0
  zero0P : ∀ l1 l2, mu0 l1 > 0 → muPlus l2 > 0 → resp 1 l1 l2 = 0
  zeroP0 : ∀ l1 l2, muPlus l1 > 0 → mu0 l2 > 0 → resp 2 l1 l2 = 0
  zeroPP : ∀ l1 l2, muPlus l1 > 0 → muPlus l2 > 0 → resp 3 l1 l2 = 0

/-- **THEOREM 3 (Pusey-Barrett-Rudolph Disjoint-Support Theorem)**:
    Under Preparation Independence (PIP), no ontic state lambda can lie in the
    support of both mu0 and muPlus: preparation supports are strictly disjoint. -/
theorem pbr_disjoint_preparation_supports {Lambda : Type} (M : PBROntologicalModel Lambda) :
    ∀ l : Lambda, ¬ (M.mu0 l > 0 ∧ M.muPlus l > 0) := by
  intro l ⟨h0, hP⟩
  have r0 := M.zero00 l l h0 h0
  have r1 := M.zero0P l l h0 hP
  have r2 := M.zeroP0 l l hP h0
  have r3 := M.zeroPP l l hP hP
  have hn := M.hNorm l l
  have hD := M.hD
  omega

/-- Equivalent positive statement: for every ontic state lambda, at least one
    of mu0(lambda) or muPlus(lambda) vanishes (psi-onticity on {|0>, |+>}). -/
theorem pbr_psi_ontic {Lambda : Type} (M : PBROntologicalModel Lambda) (l : Lambda) :
    M.mu0 l = 0 ∨ M.muPlus l = 0 := by
  have h0 := M.hMu0 l
  have hP := M.hMuP l
  have hno := pbr_disjoint_preparation_supports M l
  omega

/-- PBR outcome index orthogonal to preparation pair `(x, y)` (`false = |0>`, `true = |+>`). -/
def pbrOrthoOutcome : Bool → Bool → Fin 4
  | false, false => ⟨0, by omega⟩
  | false, true  => ⟨1, by omega⟩
  | true,  false => ⟨2, by omega⟩
  | true,  true  => ⟨3, by omega⟩

/-- Factorized two-copy preparation model under PIP: derives all four orthogonality zeros
    directly from the explicit product measure `muJoint x y l1 l2 = mu x l1 * mu y l2`. -/
structure ProductPrepModel (Lambda : Type) where
  D       : Int
  hD      : D > 0
  mu      : Bool → Lambda → Int
  hMuNN   : ∀ x l, 0 ≤ mu x l
  resp    : Fin 4 → Lambda → Lambda → Int
  hRespNN : ∀ k l1 l2, 0 ≤ resp k l1 l2
  hNorm   : ∀ l1 l2, resp 0 l1 l2 + resp 1 l1 l2 + resp 2 l1 l2 + resp 3 l1 l2 = D
  /-- Single unified PBR orthogonality condition on the explicit product weight `mu x l1 * mu y l2`. -/
  hOrtho  : ∀ x y l1 l2, mu x l1 * mu y l2 > 0 → resp (pbrOrthoOutcome x y) l1 l2 = 0

/-- Explicit factorized joint preparation weight under PIP (`muJoint x y l1 l2 = mu x l1 * mu y l2`). -/
def ProductPrepModel.muJoint {Lambda : Type} (M : ProductPrepModel Lambda)
    (x y : Bool) (l1 l2 : Lambda) : Int :=
  M.mu x l1 * M.mu y l2

/-- Constructively derives all four PBR zero fields (`zero00..zeroPP`) from the product weight. -/
def ProductPrepModel.toPBROntologicalModel {Lambda : Type} (M : ProductPrepModel Lambda) :
    PBROntologicalModel Lambda where
  D := M.D
  hD := M.hD
  mu0 := M.mu false
  muPlus := M.mu true
  hMu0 := M.hMuNN false
  hMuP := M.hMuNN true
  resp := M.resp
  hRespNN := M.hRespNN
  hNorm := M.hNorm
  zero00 := fun l1 l2 h1 h2 => M.hOrtho false false l1 l2 (Int.mul_pos h1 h2)
  zero0P := fun l1 l2 h1 h2 => M.hOrtho false true  l1 l2 (Int.mul_pos h1 h2)
  zeroP0 := fun l1 l2 h1 h2 => M.hOrtho true  false l1 l2 (Int.mul_pos h1 h2)
  zeroPP := fun l1 l2 h1 h2 => M.hOrtho true  true  l1 l2 (Int.mul_pos h1 h2)

/-- **THEOREM 3-bis (PBR Derived Constructively from Factorized Product Measure `muJoint`)**:
    Without pre-axiomatizing four separate orthogonality fields, PIP factorization
    `muJoint x y l1 l2 = mu x l1 * mu y l2` together with a single orthogonality rule
    and normalization forces strictly disjoint preparation supports on `{|0>, |+>}`. -/
theorem pbr_from_factorized_product_measure {Lambda : Type} (M : ProductPrepModel Lambda) :
    ∀ l : Lambda, ¬ (M.mu false l > 0 ∧ M.mu true l > 0) :=
  pbr_disjoint_preparation_supports M.toPBROntologicalModel

end E1_I_ObjectivityTriad.PBRCore
