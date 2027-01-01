/-
  E2_V_EmergentLagrangian.FiniteSMAlgebra
  Self-contained 32x32 finite spectral triple algebra A_F = C + H + M_3(C),
  KO-dimension 6 signs (+1, +1, -1), Yukawa/Majorana Dirac operators D_F, D_R,
  and certified algebra contract for E2-V.
  Zero external dependencies, zero axioms.
-/
import E2_V_EmergentLagrangian.GaussInt

namespace E2_V_EmergentLagrangian

/-- KO-dimension 6 real-structure signs (epsilon, epsilon', epsilon'') = (+1, +1, -1). -/
structure KO6Signs where
  eps        : Int
  epsPrime   : Int
  epsDPrime  : Int
  h_eps      : eps = 1
  h_epsPrime : epsPrime = 1
  h_epsDP    : epsDPrime = -1

/-- Peter-Weyl truncation C*(SU(2))_{j <= 1} = C + H + M_3(C) block invariants. -/
structure PeterWeylSpec where
  irrepDim0  : Nat   -- 2*0 + 1 = 1  (C)
  irrepDim12 : Nat   -- 2*(1/2) + 1 = 2 (H)
  irrepDim1  : Nat   -- 2*1 + 1 = 3  (M_3(C))
  realDimC   : Nat   -- dim_R(C) = 2
  realDimH   : Nat   -- dim_R(H) = 4
  realDimM3  : Nat   -- dim_R(M_3(C)) = 18
  cas4C      : Nat   -- 4 * j(j+1) for j=0   -> 0
  cas4H      : Nat   -- 4 * j(j+1) for j=1/2 -> 3
  cas4M3     : Nat   -- 4 * j(j+1) for j=1   -> 8
  h_irrep_sum : irrepDim0 * irrepDim0 + irrepDim12 * irrepDim12 + irrepDim1 * irrepDim1 = 14
  h_real_dim  : realDimC + realDimH + realDimM3 = 24
  h_casimirs  : cas4C = 0 ∧ cas4H = 3 ∧ cas4M3 = 8

/-- Abstract element of the finite algebra A_F = C + H + M_3(C) over Z[i]. -/
structure AFElem where
  lam : GaussInt
  q   : Mat2
  m   : Mat3

/-- Finite algebraic slot tag for each entry (i, j) of pi(a) on H_F (32x32).
    Separates finite index geometry (decidable over Fin 32 x Fin 32) from
    universal symbolic coefficients (a.lam, a.q, a.m). -/
inductive RepTag where
  | zero
  | lam
  | lamConj
  | q00
  | q01
  | q10
  | q11
  | m (r c : Fin 3)
  deriving DecidableEq, Repr

/-- Exact 32x32 slot map of pi(a) on H_F = H_p (0..15) + H_pbar (16..31).
    Ordering of H_p:
      0: nu_R, 1: e_R, 2: nu_L, 3: e_L,
      4..6: u_R (r,g,b), 7..9: d_R (r,g,b),
      10..12: u_L (r,g,b), 13..15: d_L (r,g,b). -/
def rep32Tag (i j : Fin 32) : RepTag :=
  let r := i.val
  let c := j.val
  if r < 16 ∧ c < 16 then
    if r = 0 ∧ c = 0 then .lam
    else if r = 1 ∧ c = 1 then .lamConj
    else if r = 2 ∧ c = 2 then .q00
    else if r = 2 ∧ c = 3 then .q01
    else if r = 3 ∧ c = 2 then .q10
    else if r = 3 ∧ c = 3 then .q11
    else if 4 ≤ r ∧ r < 7 ∧ c = r then .lam
    else if 7 ≤ r ∧ r < 10 ∧ c = r then .lamConj
    else if 10 ≤ r ∧ r < 13 ∧ c = r then .q00
    else if 10 ≤ r ∧ r < 13 ∧ c = r + 3 then .q01
    else if 13 ≤ r ∧ r < 16 ∧ c = r - 3 then .q10
    else if 13 ≤ r ∧ r < 16 ∧ c = r then .q11
    else .zero
  else if 16 ≤ r ∧ 16 ≤ c then
    if r < 20 ∧ c = r then .lam
    else if 20 ≤ r ∧ 20 ≤ c ∧ (r - 20) / 3 = (c - 20) / 3 then
      .m ⟨(r - 20) % 3, by omega⟩ ⟨(c - 20) % 3, by omega⟩
    else .zero
  else .zero

def evalRepTag (a : AFElem) : RepTag → GaussInt
  | .zero    => 0
  | .lam     => a.lam
  | .lamConj => a.lam.conj
  | .q00     => a.q.m00
  | .q01     => a.q.m01
  | .q10     => a.q.m10
  | .q11     => a.q.m11
  | .m r c   => a.m r c

namespace AFElem

/-- Exact 32x32 left representation pi(a) on H_F = H_p (0..15) + H_pbar (16..31). -/
def rep32 (a : AFElem) : Mat32 := fun i j => evalRepTag a (rep32Tag i j)

end AFElem

/-- Finite Yukawa slot tag for each entry (i, j) of D_F (32x32). -/
inductive DFTag where
  | zero
  | yn
  | ye
  | yu
  | yd
  deriving DecidableEq, Repr

def dfTag (i j : Fin 32) : DFTag :=
  let r := i.val
  let c := j.val
  let p (a b : Nat) : DFTag :=
    if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then .yn
    else if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then .ye
    else if (4 ≤ a ∧ a < 7 ∧ b = a + 6) ∨ (10 ≤ a ∧ a < 13 ∧ b = a - 6) then .yu
    else if (7 ≤ a ∧ a < 10 ∧ b = a + 6) ∨ (13 ≤ a ∧ a < 16 ∧ b = a - 6) then .yd
    else .zero
  if r < 16 ∧ c < 16 then p r c
  else if 16 ≤ r ∧ 16 ≤ c then p (r - 16) (c - 16)
  else .zero

def evalDFTag (yn ye yu yd : Int) : DFTag → GaussInt
  | .zero => 0
  | .yn   => GaussInt.ofInt yn
  | .ye   => GaussInt.ofInt ye
  | .yu   => GaussInt.ofInt yu
  | .yd   => GaussInt.ofInt yd

/-- Exact one-generation finite Dirac operator D_F (Yukawa block). -/
def diracDF (yn ye yu yd : Int) : Mat32 := fun i j => evalDFTag yn ye yu yd (dfTag i j)

/-- Exact right-handed Majorana operator D_R coupling nu_R (0) <-> nu_R_bar (16). -/
def diracDR (mR : Int) : Mat32 := fun i j =>
  if (i.val = 0 ∧ j.val = 16) ∨ (i.val = 16 ∧ j.val = 0) then GaussInt.ofInt mR else 0

/-- Chirality grading gamma_F on H_F: +1 on R-particles & L-antiparticles, -1 on L-particles & R-antiparticles. -/
def gammaF (i : Fin 32) : Int :=
  let r := i.val
  if r < 16 then
    if r < 2 ∨ (4 ≤ r ∧ r < 10) then 1 else -1
  else
    let r' := r - 16
    if r' < 2 ∨ (4 ≤ r' ∧ r' < 10) then -1 else 1

/-- Predicate: a 32x32 operator has strictly ZERO quark-lepton transitions in H_p (no leptoquarks). -/
def ZeroLeptoquarks (G : Mat32) : Prop :=
  ∀ i j : Fin 32, ((i.val < 4 ∧ 4 ≤ j.val ∧ j.val < 16) ∨ (4 ≤ i.val ∧ i.val < 16 ∧ j.val < 4)) → G i j = 0

/-- Certified algebraic contract packaging Peter-Weyl truncation, KO-6 signs, and order-0/1 identities. -/
structure FiniteSMAlgebraContract where
  pw             : PeterWeylSpec
  ko6            : KO6Signs
  h_gamma_anti   : ∀ i : Fin 32, gammaF (Mat32.swapIdx i) = - gammaF i
  h_zero_order   : ∀ a b : AFElem, Mat32.matEq (Mat32.comm a.rep32 (Mat32.oppAction b.rep32)) Mat32.zero
  h_first_order  : ∀ (yn ye yu yd mR : Int) (a b : AFElem),
      Mat32.matEq
        (Mat32.comm (Mat32.comm (Mat32.add (diracDF yn ye yu yd) (diracDR mR)) a.rep32) (Mat32.oppAction b.rep32))
        Mat32.zero
  h_DR_commutes  : ∀ (mR : Int) (a : AFElem),
      Mat32.matEq (Mat32.comm (diracDR mR) a.rep32) Mat32.zero
  h_rep_no_lq    : ∀ a : AFElem, ZeroLeptoquarks a.rep32
  h_opp_no_lq    : ∀ a : AFElem, ZeroLeptoquarks (Mat32.oppAction a.rep32)

end E2_V_EmergentLagrangian
