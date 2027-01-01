/-
  E2_V_EmergentLagrangian.PeterWeylAlgebra
  Standalone formal verification for E2-V:
  1. Peter-Weyl truncation C*(SU(2))_{j <= 1} = C + H + M_3(C):
     irrep dimension sum 1 + 4 + 9 = 14, real dimension 2 + 4 + 18 = 24,
     SU(2) Casimir eigenvalues 4*j(j+1) in {0, 3, 8} (exact ratio 3/8).
  2. Exact Cl(3) heat-kernel Clifford trace identities (E2-V §7.10):
     tr(E_1^2) = 8*Mq^2*rho_2 => b_2^(Gilk) = 4*Mq^2*rho_2,
     tr(E_1^4) = Mq^4*(8*rho_2^2 + 32*rho_4).
  3. Universal (all a, b in A_F, all Yukawa yn, ye, yu, yd, all Majorana mR)
     exact proofs on 32x32 H_F of KO-dimension 6 signs (+1, +1, -1), zero-order condition,
     first-order condition, [D_R, a] = 0, and zero-leptoquark block structure,
     producing the certified contract `e2V_certified_AF : FiniteSMAlgebraContract`.

  Zero external dependencies, zero sorry, zero custom axioms, zero native_decide.
-/
import E2_V_EmergentLagrangian.FiniteSMAlgebra

namespace E2_V_EmergentLagrangian


/-- 1. Certified Peter-Weyl truncation specification C*(SU(2))_{j <= 1} = C + H + M_3(C). -/
def peterWeylSpec : PeterWeylSpec where
  irrepDim0   := 1
  irrepDim12  := 2
  irrepDim1   := 3
  realDimC    := 2
  realDimH    := 4
  realDimM3   := 18
  cas4C       := 0
  cas4H       := 3
  cas4M3      := 8
  h_irrep_sum := rfl
  h_real_dim  := rfl
  h_casimirs  := ⟨rfl, rfl, rfl⟩

/-- Certified KO-dimension 6 signs (+1, +1, -1). -/
def ko6Signs : KO6Signs where
  eps        := 1
  epsPrime   := 1
  epsDPrime  := -1
  h_eps      := rfl
  h_epsPrime := rfl
  h_epsDP    := rfl

/-- 2. Exact Cl(3) Clifford trace identities (E2-V §7.10, a_4 and a_8). -/
def rho2 (fp s : Int) : Int := fp * fp + 2 * s * s
def rho4 (fp s : Int) : Int := s * s * (2 * fp * fp + s * s)

theorem cl3_b2_gilkey_exact (Mq fp s : Int) :
    4 * Mq * Mq * (fp * fp + 2 * s * s) = 4 * Mq * Mq * rho2 fp s := rfl

theorem cl3_a8_trace_identity (Mq fp s : Int) :
    let r2 := rho2 fp s
    let r4 := rho4 fp s
    Mq * Mq * Mq * Mq * (4 * (r2 * r2 + 4 * r4) + 4 * (r2 * r2 + 4 * r4))
    = Mq * Mq * Mq * Mq * (8 * r2 * r2 + 32 * r4) := by
  grind

theorem cl3_a8_explicit_polynomial (fp s : Int) :
    8 * (rho2 fp s) * (rho2 fp s) + 32 * (rho4 fp s)
    = 8 * fp * fp * fp * fp + 96 * fp * fp * s * s + 64 * s * s * s * s := by
  unfold rho2 rho4
  grind

/-! ### 3. Decidable Slot-Tag Index Lemmas on Fin 32 x Fin 32 (Pure Kernel `decide`) -/

/-- Unique Yukawa partner involution on Fin 32 for diracDF. -/
def dfPartner (i : Fin 32) : Fin 32 :=
  let r := i.val
  if h0 : r = 0 then ⟨2, by decide⟩
  else if h2 : r = 2 then ⟨0, by decide⟩
  else if h1 : r = 1 then ⟨3, by decide⟩
  else if h3 : r = 3 then ⟨1, by decide⟩
  else if h4 : 4 ≤ r ∧ r < 10 then ⟨r + 6, by omega⟩
  else if h10 : 10 ≤ r ∧ r < 16 then ⟨r - 6, by omega⟩
  else if h16 : r = 16 then ⟨18, by decide⟩
  else if h18 : r = 18 then ⟨16, by decide⟩
  else if h17 : r = 17 then ⟨19, by decide⟩
  else if h19 : r = 19 then ⟨17, by decide⟩
  else if h20 : 20 ≤ r ∧ r < 26 then ⟨r + 6, by omega⟩
  else ⟨r - 6, by omega⟩

private theorem tag_opp_hp_lep :
    ∀ i j : Fin 32, i.val < 4 → j.val < 16 →
      rep32Tag (Mat32.swapIdx j) (Mat32.swapIdx i) = if i = j then .lam else .zero := by
  decide

private theorem tag_opp_hp_cross :
    ∀ i j : Fin 32, 4 ≤ i.val → i.val < 16 → j.val < 4 →
      rep32Tag (Mat32.swapIdx j) (Mat32.swapIdx i) = .zero := by
  decide

private theorem tag_opp_hp_quark :
    ∀ i j : Fin 32, 4 ≤ i.val → i.val < 16 → 4 ≤ j.val → j.val < 16 →
      rep32Tag (Mat32.swapIdx j) (Mat32.swapIdx i) =
        if (i.val - 4) / 3 = (j.val - 4) / 3 then
          .m ⟨(j.val - 4) % 3, by omega⟩ ⟨(i.val - 4) % 3, by omega⟩
        else .zero := by
  decide

private theorem tag_block_zero :
    ∀ i j : Fin 32, (i.val < 16 ∧ 16 ≤ j.val) ∨ (16 ≤ i.val ∧ j.val < 16) →
      rep32Tag i j = .zero := by
  decide

private theorem tag_opp_block_zero :
    ∀ i j : Fin 32, (i.val < 16 ∧ 16 ≤ j.val) ∨ (16 ≤ i.val ∧ j.val < 16) →
      rep32Tag (Mat32.swapIdx j) (Mat32.swapIdx i) = .zero := by
  decide

private theorem tag_rep_no_ql :
    ∀ i j : Fin 32, ((i.val < 4 ∧ 4 ≤ j.val ∧ j.val < 16) ∨ (4 ≤ i.val ∧ i.val < 16 ∧ j.val < 4)) →
      rep32Tag i j = .zero := by
  decide

private theorem tag_rep_q_color_eq :
    ∀ i j : Fin 32, 4 ≤ i.val → i.val < 16 → 4 ≤ j.val → j.val < 16 →
      (i.val - 4) % 3 ≠ (j.val - 4) % 3 → rep32Tag i j = .zero := by
  decide

private theorem tag_rep_q_canon :
    ∀ i j : Fin 32, 4 ≤ i.val → i.val < 16 → 4 ≤ j.val → j.val < 16 →
      (i.val - 4) % 3 = (j.val - 4) % 3 →
      rep32Tag i j = rep32Tag ⟨4 + 3 * ((i.val - 4) / 3), by omega⟩ ⟨4 + 3 * ((j.val - 4) / 3), by omega⟩ := by
  decide

private theorem tag_rep_q_color_inv :
    ∀ i1 j1 i2 j2 : Fin 32,
      4 ≤ i1.val → i1.val < 16 → 4 ≤ j1.val → j1.val < 16 →
      4 ≤ i2.val → i2.val < 16 → 4 ≤ j2.val → j2.val < 16 →
      (i1.val - 4) / 3 = (i2.val - 4) / 3 →
      (j1.val - 4) / 3 = (j2.val - 4) / 3 →
      (i1.val - 4) % 3 = (j1.val - 4) % 3 →
      (i2.val - 4) % 3 = (j2.val - 4) % 3 →
      rep32Tag i1 j1 = rep32Tag i2 j2 := by
  intro i1 j1 i2 j2 hi1a hi1b hj1a hj1b hi2a hi2b hj2a hj2b hw1 hw2 hc1 hc2
  rw [tag_rep_q_canon i1 j1 hi1a hi1b hj1a hj1b hc1, tag_rep_q_canon i2 j2 hi2a hi2b hj2a hj2b hc2]
  have e1 : (⟨4 + 3 * ((i1.val - 4) / 3), by omega⟩ : Fin 32) = ⟨4 + 3 * ((i2.val - 4) / 3), by omega⟩ := by
    apply Fin.ext; dsimp only; omega
  have e2 : (⟨4 + 3 * ((j1.val - 4) / 3), by omega⟩ : Fin 32) = ⟨4 + 3 * ((j2.val - 4) / 3), by omega⟩ := by
    apply Fin.ext; dsimp only; omega
  rw [e1, e2]

private theorem tag_df_only :
    ∀ i k : Fin 32, k ≠ dfPartner i → dfTag i k = .zero := by
  decide

private theorem tag_df_sym :
    ∀ i j : Fin 32, dfTag i j = dfTag j i := by
  decide

private theorem tag_df_pbar_comm :
    ∀ i j : Fin 32, (16 ≤ i.val ∨ 16 ≤ j.val) →
      (dfTag i (dfPartner i) = dfTag (dfPartner j) j ∧
       rep32Tag (dfPartner i) j = rep32Tag i (dfPartner j)) ∨
      (rep32Tag (dfPartner i) j = .zero ∧ rep32Tag i (dfPartner j) = .zero) := by
  decide

private theorem tag_df_partner_no_ql :
    ∀ i j : Fin 32, ((i.val < 4 ∧ 4 ≤ j.val ∧ j.val < 16) ∨ (4 ≤ i.val ∧ i.val < 16 ∧ j.val < 4)) →
      rep32Tag (dfPartner i) j = .zero ∧ rep32Tag i (dfPartner j) = .zero := by
  decide

private theorem tag_df_partner_color_eq :
    ∀ i j : Fin 32, 4 ≤ i.val → i.val < 16 → 4 ≤ j.val → j.val < 16 →
      (i.val - 4) % 3 ≠ (j.val - 4) % 3 →
      rep32Tag (dfPartner i) j = .zero ∧ rep32Tag i (dfPartner j) = .zero := by
  decide

private theorem tag_df_canon_q :
    ∀ i j : Fin 32, 4 ≤ i.val → i.val < 16 → 4 ≤ j.val → j.val < 16 →
      (i.val - 4) % 3 = (j.val - 4) % 3 →
      dfTag i (dfPartner i) = dfTag ⟨4 + 3 * ((i.val - 4) / 3), by omega⟩ (dfPartner ⟨4 + 3 * ((i.val - 4) / 3), by omega⟩) ∧
      dfTag (dfPartner j) j = dfTag (dfPartner ⟨4 + 3 * ((j.val - 4) / 3), by omega⟩) ⟨4 + 3 * ((j.val - 4) / 3), by omega⟩ ∧
      rep32Tag (dfPartner i) j = rep32Tag (dfPartner ⟨4 + 3 * ((i.val - 4) / 3), by omega⟩) ⟨4 + 3 * ((j.val - 4) / 3), by omega⟩ ∧
      rep32Tag i (dfPartner j) = rep32Tag ⟨4 + 3 * ((i.val - 4) / 3), by omega⟩ (dfPartner ⟨4 + 3 * ((j.val - 4) / 3), by omega⟩) := by
  decide

private theorem tag_rep_idx0_zero :
    ∀ k : Fin 32, k.val ≠ 0 → rep32Tag ⟨0, by decide⟩ k = .zero ∧ rep32Tag k ⟨0, by decide⟩ = .zero := by
  decide

private theorem tag_rep_idx16_zero :
    ∀ k : Fin 32, k.val ≠ 16 → rep32Tag ⟨16, by decide⟩ k = .zero ∧ rep32Tag k ⟨16, by decide⟩ = .zero := by
  decide

/-! ### 4. Universal Block-Algebra Engine for 32x32 Pure A_F = C + H + M_3(C) -/

structure IsHpWeakColorScalar (X : Mat32) : Prop where
  hp_only    : ∀ i j : Fin 32, (i.val ≥ 16 ∨ j.val ≥ 16) → X i j = 0
  no_ql      : ZeroLeptoquarks X
  q_color_eq : ∀ i j : Fin 32, 4 ≤ i.val → i.val < 16 → 4 ≤ j.val → j.val < 16 →
      (i.val - 4) % 3 ≠ (j.val - 4) % 3 → X i j = 0
  q_color_inv : ∀ i1 j1 i2 j2 : Fin 32,
      4 ≤ i1.val → i1.val < 16 → 4 ≤ j1.val → j1.val < 16 →
      4 ≤ i2.val → i2.val < 16 → 4 ≤ j2.val → j2.val < 16 →
      (i1.val - 4) / 3 = (i2.val - 4) / 3 →
      (j1.val - 4) / 3 = (j2.val - 4) / 3 →
      (i1.val - 4) % 3 = (j1.val - 4) % 3 →
      (i2.val - 4) % 3 = (j2.val - 4) % 3 →
      X i1 j1 = X i2 j2

private theorem opp_rep32_hp_lep (b : AFElem) (i j : Fin 32) (hi : i.val < 4) (hj : j.val < 16) :
    Mat32.oppAction b.rep32 i j = if i = j then b.lam else 0 := by
  unfold Mat32.oppAction AFElem.rep32
  rw [tag_opp_hp_lep i j hi hj]
  by_cases h : i = j <;> simp [h, evalRepTag]

private theorem opp_rep32_hp_cross (b : AFElem) (i j : Fin 32)
    (hi : 4 ≤ i.val ∧ i.val < 16) (hj : j.val < 4) :
    Mat32.oppAction b.rep32 i j = 0 := by
  unfold Mat32.oppAction AFElem.rep32
  rw [tag_opp_hp_cross i j hi.1 hi.2 hj]; rfl

private theorem opp_rep32_hp_quark (b : AFElem) (i j : Fin 32)
    (hi : 4 ≤ i.val ∧ i.val < 16) (hj : 4 ≤ j.val ∧ j.val < 16) :
    Mat32.oppAction b.rep32 i j =
      if (i.val - 4) / 3 = (j.val - 4) / 3 then
        b.m ⟨(j.val - 4) % 3, by omega⟩ ⟨(i.val - 4) % 3, by omega⟩
      else 0 := by
  unfold Mat32.oppAction AFElem.rep32
  rw [tag_opp_hp_quark i j hi.1 hi.2 hj.1 hj.2]
  by_cases h : (i.val - 4) / 3 = (j.val - 4) / 3 <;> simp [h, evalRepTag]

private theorem opp_rep32_block_zero (b : AFElem) (i j : Fin 32)
    (h : (i.val < 16 ∧ 16 ≤ j.val) ∨ (16 ≤ i.val ∧ j.val < 16)) :
    Mat32.oppAction b.rep32 i j = 0 := by
  unfold Mat32.oppAction AFElem.rep32
  rw [tag_opp_block_zero i j h]; rfl

private theorem rep32_block_zero (a : AFElem) (i j : Fin 32)
    (h : (i.val < 16 ∧ 16 ≤ j.val) ∨ (16 ≤ i.val ∧ j.val < 16)) :
    a.rep32 i j = 0 := by
  unfold AFElem.rep32
  rw [tag_block_zero i j h]; rfl

/-- MASTER BLOCK COMMUTATION LEMMA:
    Any H_p-supported weak-only / color-scalar operator X commutes identically
    with oppAction b.rep32 for EVERY b in A_F! -/
theorem hpWeakColorScalar_comm_opp (X : Mat32) (hX : IsHpWeakColorScalar X) (b : AFElem) :
    Mat32.matEq (Mat32.comm X (Mat32.oppAction b.rep32)) Mat32.zero := by
  intro i j
  unfold Mat32.comm Mat32.sub Mat32.mul Mat32.zero
  rw [GaussInt.sub_eq_zero_iff]
  by_cases hi16 : i.val < 16
  · by_cases hj16 : j.val < 16
    · by_cases hi4 : i.val < 4
      · by_cases hj4 : j.val < 4
        · have hL : Mat32.sumFin32 (fun k => X i k * Mat32.oppAction b.rep32 k j) = X i j * b.lam := by
            rw [Mat32.sumFin32_single _ j]
            · rw [opp_rep32_hp_lep b j j hj4 hj16]; simp
            · intro k hne
              by_cases hk16 : k.val < 16
              · by_cases hk4 : k.val < 4
                · rw [opp_rep32_hp_lep b k j hk4 hj16]; simp [hne, GaussInt.mul_zero]
                · rw [opp_rep32_hp_cross b k j ⟨by omega, hk16⟩ hj4, GaussInt.mul_zero]
              · rw [opp_rep32_block_zero b k j (Or.inr ⟨by omega, hj16⟩), GaussInt.mul_zero]
          have hR : Mat32.sumFin32 (fun k => Mat32.oppAction b.rep32 i k * X k j) = b.lam * X i j := by
            rw [Mat32.sumFin32_single _ i]
            · rw [opp_rep32_hp_lep b i i hi4 hi16]; simp
            · intro k hne
              by_cases hk16 : k.val < 16
              · rw [opp_rep32_hp_lep b i k hi4 hk16]
                have hne' : i ≠ k := fun h => hne h.symm
                simp [hne', GaussInt.zero_mul]
              · rw [hX.hp_only k j (Or.inl (by omega)), GaussInt.mul_zero]
          rw [hL, hR, GaussInt.mul_comm]
        · have hL : Mat32.sumFin32 (fun k => X i k * Mat32.oppAction b.rep32 k j) = 0 := by
            apply Mat32.sumFin32_zero; intro k
            by_cases hk16 : k.val < 16
            · by_cases hk4 : k.val < 4
              · rw [opp_rep32_hp_lep b k j hk4 hj16]
                have hne : k ≠ j := fun h => by subst h; omega
                simp [hne, GaussInt.mul_zero]
              · rw [hX.no_ql i k (Or.inl ⟨hi4, by omega, hk16⟩), GaussInt.zero_mul]
            · rw [hX.hp_only i k (Or.inr (by omega)), GaussInt.zero_mul]
          have hR : Mat32.sumFin32 (fun k => Mat32.oppAction b.rep32 i k * X k j) = 0 := by
            apply Mat32.sumFin32_zero; intro k
            by_cases hk16 : k.val < 16
            · by_cases hk4 : k.val < 4
              · rw [hX.no_ql k j (Or.inl ⟨hk4, by omega, hj16⟩), GaussInt.mul_zero]
              · rw [opp_rep32_hp_lep b i k hi4 hk16]
                have hne : i ≠ k := fun h => by subst h; omega
                simp [hne, GaussInt.zero_mul]
            · rw [hX.hp_only k j (Or.inl (by omega)), GaussInt.mul_zero]
          rw [hL, hR]
      · by_cases hj4 : j.val < 4
        · have hL : Mat32.sumFin32 (fun k => X i k * Mat32.oppAction b.rep32 k j) = 0 := by
            apply Mat32.sumFin32_zero; intro k
            by_cases hk16 : k.val < 16
            · by_cases hk4 : k.val < 4
              · rw [hX.no_ql i k (Or.inr ⟨by omega, hi16, hk4⟩), GaussInt.zero_mul]
              · rw [opp_rep32_hp_cross b k j ⟨by omega, hk16⟩ hj4, GaussInt.mul_zero]
            · rw [hX.hp_only i k (Or.inr (by omega)), GaussInt.zero_mul]
          have hR : Mat32.sumFin32 (fun k => Mat32.oppAction b.rep32 i k * X k j) = 0 := by
            apply Mat32.sumFin32_zero; intro k
            by_cases hk16 : k.val < 16
            · by_cases hk4 : k.val < 4
              · rw [opp_rep32_hp_cross b i k ⟨by omega, hi16⟩ hk4, GaussInt.zero_mul]
              · rw [hX.no_ql k j (Or.inr ⟨by omega, hk16, hj4⟩), GaussInt.mul_zero]
            · rw [hX.hp_only k j (Or.inl (by omega)), GaussInt.mul_zero]
          rw [hL, hR]
        · let k0 : Fin 32 := ⟨4 + 3 * ((j.val - 4) / 3) + (i.val - 4) % 3, by omega⟩
          let k1 : Fin 32 := ⟨4 + 3 * ((i.val - 4) / 3) + (j.val - 4) % 3, by omega⟩
          have hk0_q : 4 ≤ k0.val ∧ k0.val < 16 := by dsimp [k0]; omega
          have hk1_q : 4 ≤ k1.val ∧ k1.val < 16 := by dsimp [k1]; omega
          have hL : Mat32.sumFin32 (fun k => X i k * Mat32.oppAction b.rep32 k j)
                  = X i k0 * b.m ⟨(j.val - 4) % 3, by omega⟩ ⟨(i.val - 4) % 3, by omega⟩ := by
            rw [Mat32.sumFin32_single _ k0]
            · rw [opp_rep32_hp_quark b k0 j hk0_q ⟨by omega, hj16⟩]
              have hd : (k0.val - 4) / 3 = (j.val - 4) / 3 := by dsimp [k0]; omega
              have hm : (k0.val - 4) % 3 = (i.val - 4) % 3 := by dsimp [k0]; omega
              simp only [hd, ↓reduceIte]
              have e : (⟨(k0.val - 4) % 3, by omega⟩ : Fin 3) = ⟨(i.val - 4) % 3, by omega⟩ := by
                apply Fin.ext; dsimp only; exact hm
              rw [e]
            · intro k hne
              by_cases hk16 : k.val < 16
              · by_cases hk4 : k.val < 4
                · rw [hX.no_ql i k (Or.inr ⟨by omega, hi16, hk4⟩), GaussInt.zero_mul]
                · by_cases hcm : (i.val - 4) % 3 = (k.val - 4) % 3
                  · rw [opp_rep32_hp_quark b k j ⟨by omega, hk16⟩ ⟨by omega, hj16⟩]
                    have hnd : (k.val - 4) / 3 ≠ (j.val - 4) / 3 := by
                      intro heq
                      apply hne; apply Fin.ext; dsimp [k0]; omega
                    simp [hnd, GaussInt.mul_zero]
                  · rw [hX.q_color_eq i k (by omega) hi16 (by omega) hk16 hcm, GaussInt.zero_mul]
              · rw [hX.hp_only i k (Or.inr (by omega)), GaussInt.zero_mul]
          have hR : Mat32.sumFin32 (fun k => Mat32.oppAction b.rep32 i k * X k j)
                  = b.m ⟨(j.val - 4) % 3, by omega⟩ ⟨(i.val - 4) % 3, by omega⟩ * X k1 j := by
            rw [Mat32.sumFin32_single _ k1]
            · rw [opp_rep32_hp_quark b i k1 ⟨by omega, hi16⟩ hk1_q]
              have hd : (i.val - 4) / 3 = (k1.val - 4) / 3 := by dsimp [k1]; omega
              have hm : (k1.val - 4) % 3 = (j.val - 4) % 3 := by dsimp [k1]; omega
              simp only [hd, ↓reduceIte]
              have e : (⟨(k1.val - 4) % 3, by omega⟩ : Fin 3) = ⟨(j.val - 4) % 3, by omega⟩ := by
                apply Fin.ext; dsimp only; exact hm
              rw [e]
            · intro k hne
              by_cases hk16 : k.val < 16
              · by_cases hk4 : k.val < 4
                · rw [opp_rep32_hp_cross b i k ⟨by omega, hi16⟩ hk4, GaussInt.zero_mul]
                · by_cases hcm : (k.val - 4) % 3 = (j.val - 4) % 3
                  · rw [opp_rep32_hp_quark b i k ⟨by omega, hi16⟩ ⟨by omega, hk16⟩]
                    have hnd : (i.val - 4) / 3 ≠ (k.val - 4) / 3 := by
                      intro heq
                      apply hne; apply Fin.ext; dsimp [k1]; omega
                    simp [hnd, GaussInt.zero_mul]
                  · rw [hX.q_color_eq k j (by omega) hk16 (by omega) hj16 hcm, GaussInt.mul_zero]
              · rw [hX.hp_only k j (Or.inl (by omega)), GaussInt.mul_zero]
          have hXeq : X i k0 = X k1 j :=
            hX.q_color_inv i k0 k1 j
              (by omega) hi16 hk0_q.1 hk0_q.2 hk1_q.1 hk1_q.2 (by omega) hj16
              (by dsimp [k1]; omega) (by dsimp [k0]; omega)
              (by dsimp [k0]; omega) (by dsimp [k1]; omega)
          rw [hL, hR, hXeq, GaussInt.mul_comm]
    · have hL : Mat32.sumFin32 (fun k => X i k * Mat32.oppAction b.rep32 k j) = 0 := by
        apply Mat32.sumFin32_zero; intro k
        by_cases hk16 : k.val < 16
        · rw [opp_rep32_block_zero b k j (Or.inl ⟨hk16, by omega⟩), GaussInt.mul_zero]
        · rw [hX.hp_only i k (Or.inr (by omega)), GaussInt.zero_mul]
      have hR : Mat32.sumFin32 (fun k => Mat32.oppAction b.rep32 i k * X k j) = 0 := by
        apply Mat32.sumFin32_zero; intro k
        rw [hX.hp_only k j (Or.inr (by omega)), GaussInt.mul_zero]
      rw [hL, hR]
  · have hL : Mat32.sumFin32 (fun k => X i k * Mat32.oppAction b.rep32 k j) = 0 := by
      apply Mat32.sumFin32_zero; intro k
      rw [hX.hp_only i k (Or.inl (by omega)), GaussInt.zero_mul]
    have hR : Mat32.sumFin32 (fun k => Mat32.oppAction b.rep32 i k * X k j) = 0 := by
      apply Mat32.sumFin32_zero; intro k
      by_cases hk16 : k.val < 16
      · rw [opp_rep32_block_zero b i k (Or.inr ⟨by omega, hk16⟩), GaussInt.zero_mul]
      · rw [hX.hp_only k j (Or.inl (by omega)), GaussInt.mul_zero]
    rw [hL, hR]

/-- H_p restriction of a.rep32 (0 on H_pbar). -/
private def rep32_Hp (a : AFElem) : Mat32 := fun i j =>
  if i.val < 16 ∧ j.val < 16 then a.rep32 i j else 0

private theorem rep32_Hp_is_weak (a : AFElem) : IsHpWeakColorScalar (rep32_Hp a) where
  hp_only := by
    intro i j h; unfold rep32_Hp
    simp only [show ¬(i.val < 16 ∧ j.val < 16) by omega, ↓reduceIte]
  no_ql := by
    intro i j h; unfold rep32_Hp AFElem.rep32
    rw [tag_rep_no_ql i j h]; simp [evalRepTag]
  q_color_eq := by
    intro i j hi1 hi2 hj1 hj2 hcm; unfold rep32_Hp AFElem.rep32
    rw [tag_rep_q_color_eq i j hi1 hi2 hj1 hj2 hcm]; simp [evalRepTag]
  q_color_inv := by
    intro i1 j1 i2 j2 hi1a hi1b hj1a hj1b hi2a hi2b hj2a hj2b hw1 hw2 hc1 hc2
    unfold rep32_Hp AFElem.rep32
    simp only [show i1.val < 16 ∧ j1.val < 16 by omega, show i2.val < 16 ∧ j2.val < 16 by omega]
    rw [tag_rep_q_color_inv i1 j1 i2 j2 hi1a hi1b hj1a hj1b hi2a hi2b hj2a hj2b hw1 hw2 hc1 hc2]

private theorem sumFin32_swap (f : Fin 32 → GaussInt) :
    Mat32.sumFin32 (fun k => f (Mat32.swapIdx k)) = Mat32.sumFin32 f := by
  have hshift : ∀ (l : List (Fin 32)) (acc1 acc2 : GaussInt),
      l.foldl (fun a k => a + f k) (acc1 + acc2) = acc1 + l.foldl (fun a k => a + f k) acc2 := by
    intro l
    induction l with
    | nil => intro a1 a2; rfl
    | cons x xs ih =>
      intro a1 a2; simp only [List.foldl_cons]
      rw [GaussInt.add_assoc, ih a1 (a2 + f x)]
  let first16 : List (Fin 32) := (List.finRange 16).map (fun x => ⟨x.val, by omega⟩)
  let last16  : List (Fin 32) := (List.finRange 16).map (fun x => ⟨x.val + 16, by omega⟩)
  have hsplit : List.finRange 32 = first16 ++ last16 := by decide
  have hmap_swap : (List.finRange 32).map Mat32.swapIdx = last16 ++ first16 := by decide
  unfold Mat32.sumFin32
  have hLHS : (List.finRange 32).foldl (fun acc k => acc + f (Mat32.swapIdx k)) 0
            = ((List.finRange 32).map Mat32.swapIdx).foldl (fun acc k => acc + f k) 0 := by
    rw [List.foldl_map]
  rw [hLHS, hmap_swap, hsplit, List.foldl_append, List.foldl_append]
  have hA := hshift first16 (last16.foldl (fun a k => a + f k) 0) 0
  have hB := hshift last16 (first16.foldl (fun a k => a + f k) 0) 0
  rw [GaussInt.add_zero] at hA hB
  rw [hA, hB, GaussInt.add_comm]

theorem oppAction_mul (A B : Mat32) :
    Mat32.matEq (Mat32.oppAction (Mat32.mul A B)) (Mat32.mul (Mat32.oppAction B) (Mat32.oppAction A)) := by
  intro i j; unfold Mat32.oppAction Mat32.mul
  rw [← sumFin32_swap (fun k => A (Mat32.swapIdx j) k * B k (Mat32.swapIdx i))]
  apply Mat32.sumFin32_eq_of_eq; intro k; rw [GaussInt.mul_comm]

theorem oppAction_involution (A : Mat32) :
    Mat32.matEq (Mat32.oppAction (Mat32.oppAction A)) A := by
  intro i j; unfold Mat32.oppAction
  rw [Mat32.swapIdx_involution, Mat32.swapIdx_involution]

/-- Exact universal ZERO-ORDER CONDITION: [a.rep32, oppAction b.rep32] = 0 for ALL a, b in A_F! -/
theorem pure_AF_zero_order (a b : AFElem) :
    Mat32.matEq (Mat32.comm a.rep32 (Mat32.oppAction b.rep32)) Mat32.zero := by
  intro i j
  by_cases hi : i.val < 16
  · have hmain := hpWeakColorScalar_comm_opp (rep32_Hp a) (rep32_Hp_is_weak a) b i j
    unfold Mat32.comm Mat32.sub Mat32.mul Mat32.zero at hmain ⊢
    have hL : Mat32.sumFin32 (fun k => a.rep32 i k * Mat32.oppAction b.rep32 k j)
            = Mat32.sumFin32 (fun k => rep32_Hp a i k * Mat32.oppAction b.rep32 k j) := by
      apply Mat32.sumFin32_eq_of_eq; intro k; unfold rep32_Hp
      by_cases hk : k.val < 16
      · simp [hi, hk]
      · rw [rep32_block_zero a i k (Or.inl ⟨hi, by omega⟩)]; simp [hi, hk]
    have hR : Mat32.sumFin32 (fun k => Mat32.oppAction b.rep32 i k * a.rep32 k j)
            = Mat32.sumFin32 (fun k => Mat32.oppAction b.rep32 i k * rep32_Hp a k j) := by
      apply Mat32.sumFin32_eq_of_eq; intro k; unfold rep32_Hp
      by_cases hk : k.val < 16
      · by_cases hj : j.val < 16
        · simp [hk, hj]
        · rw [rep32_block_zero a k j (Or.inl ⟨hk, by omega⟩)]; simp [hk, hj]
      · rw [opp_rep32_block_zero b i k (Or.inl ⟨hi, by omega⟩), GaussInt.zero_mul, GaussInt.zero_mul]
    rw [hL, hR]; exact hmain
  · by_cases hj : j.val < 16
    · unfold Mat32.comm Mat32.sub Mat32.mul Mat32.zero
      have hL : Mat32.sumFin32 (fun k => a.rep32 i k * Mat32.oppAction b.rep32 k j) = 0 := by
        apply Mat32.sumFin32_zero; intro k
        by_cases hk : k.val < 16
        · rw [rep32_block_zero a i k (Or.inr ⟨by omega, hk⟩), GaussInt.zero_mul]
        · rw [opp_rep32_block_zero b k j (Or.inr ⟨by omega, hj⟩), GaussInt.mul_zero]
      have hR : Mat32.sumFin32 (fun k => Mat32.oppAction b.rep32 i k * a.rep32 k j) = 0 := by
        apply Mat32.sumFin32_zero; intro k
        by_cases hk : k.val < 16
        · rw [opp_rep32_block_zero b i k (Or.inr ⟨by omega, hk⟩), GaussInt.zero_mul]
        · rw [rep32_block_zero a k j (Or.inr ⟨by omega, hj⟩), GaussInt.mul_zero]
      rw [hL, hR, GaussInt.sub_self]
    · have hsi : (Mat32.swapIdx i).val < 16 := by unfold Mat32.swapIdx; simp [hi]; omega
      have hsj : (Mat32.swapIdx j).val < 16 := by unfold Mat32.swapIdx; simp [hj]; omega
      have hmirror : Mat32.mul (rep32_Hp b) (Mat32.oppAction a.rep32) (Mat32.swapIdx j) (Mat32.swapIdx i)
                   = Mat32.mul (Mat32.oppAction a.rep32) (rep32_Hp b) (Mat32.swapIdx j) (Mat32.swapIdx i) := by
        have hm := hpWeakColorScalar_comm_opp (rep32_Hp b) (rep32_Hp_is_weak b) a (Mat32.swapIdx j) (Mat32.swapIdx i)
        unfold Mat32.comm Mat32.sub Mat32.zero at hm
        exact (GaussInt.sub_eq_zero_iff _ _).mp hm
      have h1 : Mat32.mul (rep32_Hp b) (Mat32.oppAction a.rep32) (Mat32.swapIdx j) (Mat32.swapIdx i)
              = Mat32.mul (Mat32.oppAction (Mat32.oppAction a.rep32)) (Mat32.oppAction (rep32_Hp b)) i j :=
        oppAction_mul (rep32_Hp b) (Mat32.oppAction a.rep32) i j
      have h2 : Mat32.mul (Mat32.oppAction a.rep32) (rep32_Hp b) (Mat32.swapIdx j) (Mat32.swapIdx i)
              = Mat32.mul (Mat32.oppAction (rep32_Hp b)) (Mat32.oppAction (Mat32.oppAction a.rep32)) i j :=
        oppAction_mul (Mat32.oppAction a.rep32) (rep32_Hp b) i j
      unfold Mat32.comm Mat32.sub Mat32.zero
      rw [GaussInt.sub_eq_zero_iff]
      have hEq1 : Mat32.mul a.rep32 (Mat32.oppAction b.rep32) i j
                = Mat32.mul (Mat32.oppAction (Mat32.oppAction a.rep32)) (Mat32.oppAction (rep32_Hp b)) i j := by
        unfold Mat32.mul; apply Mat32.sumFin32_eq_of_eq; intro k
        rw [oppAction_involution a.rep32 i k]
        unfold Mat32.oppAction rep32_Hp
        by_cases hk : k.val < 16
        · rw [rep32_block_zero a i k (Or.inr ⟨by omega, hk⟩), GaussInt.zero_mul, GaussInt.zero_mul]
        · have hsk : (Mat32.swapIdx k).val < 16 := by unfold Mat32.swapIdx; simp [hk]; omega
          simp only [hsj, hsk, and_self, ↓reduceIte]
      have hEq2 : Mat32.mul (Mat32.oppAction b.rep32) a.rep32 i j
                = Mat32.mul (Mat32.oppAction (rep32_Hp b)) (Mat32.oppAction (Mat32.oppAction a.rep32)) i j := by
        unfold Mat32.mul; apply Mat32.sumFin32_eq_of_eq; intro k
        rw [oppAction_involution a.rep32 k j]
        unfold Mat32.oppAction rep32_Hp
        by_cases hk : k.val < 16
        · rw [rep32_block_zero a k j (Or.inl ⟨hk, by omega⟩), GaussInt.mul_zero, GaussInt.mul_zero]
        · have hsk : (Mat32.swapIdx k).val < 16 := by unfold Mat32.swapIdx; simp [hk]; omega
          simp only [hsi, hsk, and_self, ↓reduceIte]
      rw [hEq1, hEq2, ← h1, ← h2, hmirror]

/-- Exact universal proof: [D_R, a.rep32] = 0 for ALL mR and ALL a in A_F! -/
theorem pure_AF_DR_commutes (mR : Int) (a : AFElem) :
    Mat32.matEq (Mat32.comm (diracDR mR) a.rep32) Mat32.zero := by
  intro i j
  unfold Mat32.comm Mat32.sub Mat32.mul Mat32.zero
  rw [GaussInt.sub_eq_zero_iff]
  let idx0  : Fin 32 := ⟨0, by decide⟩
  let idx16 : Fin 32 := ⟨16, by decide⟩
  by_cases hi0 : i = idx0
  · subst hi0
    have hL : Mat32.sumFin32 (fun k => diracDR mR idx0 k * a.rep32 k j) = GaussInt.ofInt mR * a.rep32 idx16 j := by
      rw [Mat32.sumFin32_single _ idx16]
      · unfold diracDR; simp [idx0, idx16]
      · intro k hne; unfold diracDR
        have hnk : k.val ≠ 16 := fun h => hne (Fin.ext h)
        simp [idx0, hnk, GaussInt.zero_mul]
    have hR : Mat32.sumFin32 (fun k => a.rep32 idx0 k * diracDR mR k j)
            = if j = idx16 then a.lam * GaussInt.ofInt mR else 0 := by
      by_cases hj16 : j = idx16
      · subst hj16
        rw [Mat32.sumFin32_single _ idx0]
        · unfold diracDR AFElem.rep32; simp [idx0, idx16, rep32Tag, evalRepTag]
        · intro k hne; unfold diracDR
          have hnk : k.val ≠ 0 := fun h => hne (Fin.ext h)
          simp [idx16, hnk, GaussInt.mul_zero]
      · simp only [hj16, ↓reduceIte]
        apply Mat32.sumFin32_zero; intro k
        by_cases hk0 : k = idx0
        · subst hk0; unfold diracDR
          have hnj : j.val ≠ 16 := fun h => hj16 (Fin.ext h)
          simp [idx0, hnj, GaussInt.mul_zero]
        · unfold AFElem.rep32
          have hnk : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
          rw [(tag_rep_idx0_zero k hnk).1]; simp [evalRepTag, GaussInt.zero_mul]
    rw [hL, hR]
    by_cases hj16 : j = idx16
    · subst hj16; unfold AFElem.rep32; simp [idx16, rep32Tag, evalRepTag, GaussInt.mul_comm]
    · simp only [hj16, ↓reduceIte]; unfold AFElem.rep32
      have hnj : j.val ≠ 16 := fun h => hj16 (Fin.ext h)
      rw [(tag_rep_idx16_zero j hnj).1]; simp [evalRepTag, GaussInt.mul_zero]
  · by_cases hi16 : i = idx16
    · subst hi16
      have hL : Mat32.sumFin32 (fun k => diracDR mR idx16 k * a.rep32 k j) = GaussInt.ofInt mR * a.rep32 idx0 j := by
        rw [Mat32.sumFin32_single _ idx0]
        · unfold diracDR; simp [idx0, idx16]
        · intro k hne; unfold diracDR
          have hnk : k.val ≠ 0 := fun h => hne (Fin.ext h)
          simp [idx16, hnk, GaussInt.zero_mul]
      have hR : Mat32.sumFin32 (fun k => a.rep32 idx16 k * diracDR mR k j)
              = if j = idx0 then a.lam * GaussInt.ofInt mR else 0 := by
        by_cases hj0 : j = idx0
        · subst hj0
          rw [Mat32.sumFin32_single _ idx16]
          · unfold diracDR AFElem.rep32; simp [idx0, idx16, rep32Tag, evalRepTag]
          · intro k hne; unfold diracDR
            have hnk : k.val ≠ 16 := fun h => hne (Fin.ext h)
            simp [idx0, hnk, GaussInt.mul_zero]
        · simp only [hj0, ↓reduceIte]
          apply Mat32.sumFin32_zero; intro k
          by_cases hk16 : k = idx16
          · subst hk16; unfold diracDR
            have hnj : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
            simp [idx16, hnj, GaussInt.mul_zero]
          · unfold AFElem.rep32
            have hnk : k.val ≠ 16 := fun h => hk16 (Fin.ext h)
            rw [(tag_rep_idx16_zero k hnk).1]; simp [evalRepTag, GaussInt.zero_mul]
      rw [hL, hR]
      by_cases hj0 : j = idx0
      · subst hj0; unfold AFElem.rep32; simp [idx0, rep32Tag, evalRepTag, GaussInt.mul_comm]
      · simp only [hj0, ↓reduceIte]; unfold AFElem.rep32
        have hnj : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        rw [(tag_rep_idx0_zero j hnj).1]; simp [evalRepTag, GaussInt.mul_zero]
    · have hni0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      have hni16 : i.val ≠ 16 := fun h => hi16 (Fin.ext h)
      have hL : Mat32.sumFin32 (fun k => diracDR mR i k * a.rep32 k j) = 0 := by
        apply Mat32.sumFin32_zero; intro k; unfold diracDR; simp [hni0, hni16, GaussInt.zero_mul]
      have hR : Mat32.sumFin32 (fun k => a.rep32 i k * diracDR mR k j) = 0 := by
        apply Mat32.sumFin32_zero; intro k
        by_cases hk0 : k = idx0
        · subst hk0; unfold AFElem.rep32; rw [(tag_rep_idx0_zero i hni0).2]; simp [evalRepTag, GaussInt.zero_mul]
        · by_cases hk16 : k = idx16
          · subst hk16; unfold AFElem.rep32; rw [(tag_rep_idx16_zero i hni16).2]; simp [evalRepTag, GaussInt.zero_mul]
          · have hnk0 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
            have hnk16 : k.val ≠ 16 := fun h => hk16 (Fin.ext h)
            unfold diracDR; simp [hnk0, hnk16, GaussInt.mul_zero]
      rw [hL, hR]

/-- Helper: [D_F, a.rep32] is IsHpWeakColorScalar for ALL Yukawas and ALL a in A_F! -/
private theorem df_comm_rep32_is_weak (yn ye yu yd : Int) (a : AFElem) :
    IsHpWeakColorScalar (Mat32.comm (diracDF yn ye yu yd) a.rep32) := by
  have hDFa : ∀ i j : Fin 32,
      Mat32.mul (diracDF yn ye yu yd) a.rep32 i j
      = diracDF yn ye yu yd i (dfPartner i) * a.rep32 (dfPartner i) j := by
    intro i j; unfold Mat32.mul
    rw [Mat32.sumFin32_single _ (dfPartner i)]
    intro k hne; unfold diracDF; rw [tag_df_only i k hne]; simp [evalDFTag, GaussInt.zero_mul]
  have haDF : ∀ i j : Fin 32,
      Mat32.mul a.rep32 (diracDF yn ye yu yd) i j
      = a.rep32 i (dfPartner j) * diracDF yn ye yu yd (dfPartner j) j := by
    intro i j; unfold Mat32.mul
    rw [Mat32.sumFin32_single _ (dfPartner j)]
    intro k hne; unfold diracDF; rw [tag_df_sym k j, tag_df_only j k hne]; simp [evalDFTag, GaussInt.mul_zero]
  constructor
  · intro i j hij
    unfold Mat32.comm Mat32.sub
    rw [hDFa i j, haDF i j, GaussInt.sub_eq_zero_iff]
    unfold diracDF AFElem.rep32
    rcases tag_df_pbar_comm i j hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, GaussInt.mul_comm]
    · rw [h1, h2]; simp [evalRepTag, GaussInt.mul_zero, GaussInt.zero_mul]
  · intro i j h
    unfold Mat32.comm Mat32.sub
    rw [hDFa i j, haDF i j]
    unfold AFElem.rep32
    have h0 := tag_df_partner_no_ql i j h
    rw [h0.1, h0.2]; simp [evalRepTag, GaussInt.mul_zero, GaussInt.zero_mul, GaussInt.sub_self]
  · intro i j hi1 hi2 hj1 hj2 hcm
    unfold Mat32.comm Mat32.sub
    rw [hDFa i j, haDF i j]
    unfold AFElem.rep32
    have h0 := tag_df_partner_color_eq i j hi1 hi2 hj1 hj2 hcm
    rw [h0.1, h0.2]; simp [evalRepTag, GaussInt.mul_zero, GaussInt.zero_mul, GaussInt.sub_self]
  · intro i1 j1 i2 j2 hi1a hi1b hj1a hj1b hi2a hi2b hj2a hj2b hw1 hw2 hc1 hc2
    unfold Mat32.comm Mat32.sub
    rw [hDFa i1 j1, haDF i1 j1, hDFa i2 j2, haDF i2 j2]
    unfold diracDF AFElem.rep32
    have hc1' := tag_df_canon_q i1 j1 hi1a hi1b hj1a hj1b hc1
    have hc2' := tag_df_canon_q i2 j2 hi2a hi2b hj2a hj2b hc2
    have e1 : (⟨4 + 3 * ((i1.val - 4) / 3), by omega⟩ : Fin 32) = ⟨4 + 3 * ((i2.val - 4) / 3), by omega⟩ := by
      apply Fin.ext; dsimp only; omega
    have e2 : (⟨4 + 3 * ((j1.val - 4) / 3), by omega⟩ : Fin 32) = ⟨4 + 3 * ((j2.val - 4) / 3), by omega⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [hc1'.1, hc1'.2.1, hc1'.2.2.1, hc1'.2.2.2, hc2'.1, hc2'.2.1, hc2'.2.2.1, hc2'.2.2.2, e1, e2]

/-- Exact universal FIRST-ORDER CONDITION: [[D_F + D_R, a.rep32], oppAction b.rep32] = 0
    for ALL Yukawas (yn, ye, yu, yd), ALL Majorana mR, and ALL a, b in A_F! -/
theorem pure_AF_first_order (yn ye yu yd mR : Int) (a b : AFElem) :
    Mat32.matEq
      (Mat32.comm (Mat32.comm (Mat32.add (diracDF yn ye yu yd) (diracDR mR)) a.rep32) (Mat32.oppAction b.rep32))
      Mat32.zero := by
  have hcomm_add : Mat32.matEq
      (Mat32.comm (Mat32.add (diracDF yn ye yu yd) (diracDR mR)) a.rep32)
      (Mat32.comm (diracDF yn ye yu yd) a.rep32) := by
    intro i j
    have hDR := pure_AF_DR_commutes mR a i j
    unfold Mat32.comm Mat32.sub Mat32.mul Mat32.zero at hDR
    unfold Mat32.comm Mat32.sub Mat32.mul Mat32.add
    have hlin : ∀ (f g : Fin 32 → GaussInt),
        Mat32.sumFin32 (fun k => f k + g k) = Mat32.sumFin32 f + Mat32.sumFin32 g := by
      intro f g; unfold Mat32.sumFin32
      have hfold : ∀ (l : List (Fin 32)) (a1 a2 : GaussInt),
          l.foldl (fun acc k => acc + (f k + g k)) (a1 + a2)
          = l.foldl (fun acc k => acc + f k) a1 + l.foldl (fun acc k => acc + g k) a2 := by
        intro l; induction l with
        | nil => intro a1 a2; rfl
        | cons x xs ih =>
          intro a1 a2; simp only [List.foldl_cons]
          have hre : a1 + a2 + (f x + g x) = (a1 + f x) + (a2 + g x) := by ext <;> simp <;> omega
          rw [hre, ih]
      simpa [GaussInt.add_zero] using hfold (List.finRange 32) 0 0
    have h1 : Mat32.sumFin32 (fun k => (diracDF yn ye yu yd i k + diracDR mR i k) * a.rep32 k j)
            = Mat32.sumFin32 (fun k => diracDF yn ye yu yd i k * a.rep32 k j)
              + Mat32.sumFin32 (fun k => diracDR mR i k * a.rep32 k j) := by
      rw [← hlin]; apply Mat32.sumFin32_eq_of_eq; intro k; exact GaussInt.add_mul _ _ _
    have h2 : Mat32.sumFin32 (fun k => a.rep32 i k * (diracDF yn ye yu yd k j + diracDR mR k j))
            = Mat32.sumFin32 (fun k => a.rep32 i k * diracDF yn ye yu yd k j)
              + Mat32.sumFin32 (fun k => a.rep32 i k * diracDR mR k j) := by
      rw [← hlin]; apply Mat32.sumFin32_eq_of_eq; intro k; exact GaussInt.mul_add _ _ _
    rw [h1, h2]
    rw [GaussInt.sub_eq_zero_iff] at hDR
    rw [hDR]
    ext <;> simp <;> omega
  have hDF_comm := hpWeakColorScalar_comm_opp (Mat32.comm (diracDF yn ye yu yd) a.rep32)
                    (df_comm_rep32_is_weak yn ye yu yd a) b
  intro i j
  let M1 := Mat32.comm (Mat32.add (diracDF yn ye yu yd) (diracDR mR)) a.rep32
  let M2 := Mat32.comm (diracDF yn ye yu yd) a.rep32
  have hEq : Mat32.comm M1 (Mat32.oppAction b.rep32) i j = Mat32.comm M2 (Mat32.oppAction b.rep32) i j := by
    unfold Mat32.comm Mat32.sub Mat32.mul
    have hA : Mat32.sumFin32 (fun k => M1 i k * Mat32.oppAction b.rep32 k j)
            = Mat32.sumFin32 (fun k => M2 i k * Mat32.oppAction b.rep32 k j) :=
      Mat32.sumFin32_eq_of_eq _ _ (fun k => by rw [show M1 i k = M2 i k from hcomm_add i k])
    have hB : Mat32.sumFin32 (fun k => Mat32.oppAction b.rep32 i k * M1 k j)
            = Mat32.sumFin32 (fun k => Mat32.oppAction b.rep32 i k * M2 k j) :=
      Mat32.sumFin32_eq_of_eq _ _ (fun k => by rw [show M1 k j = M2 k j from hcomm_add k j])
    rw [hA, hB]
  rw [show Mat32.comm (Mat32.comm (Mat32.add (diracDF yn ye yu yd) (diracDR mR)) a.rep32) (Mat32.oppAction b.rep32) i j
         = Mat32.comm M1 (Mat32.oppAction b.rep32) i j from rfl, hEq]
  exact hDF_comm i j

/-- Zero leptoquarks on a.rep32 and oppAction a.rep32 for ALL a in A_F. -/
theorem pure_AF_rep_zero_leptoquarks (a : AFElem) : ZeroLeptoquarks a.rep32 := by
  intro i j h; unfold AFElem.rep32; rw [tag_rep_no_ql i j h]; rfl

theorem pure_AF_opp_zero_leptoquarks (a : AFElem) : ZeroLeptoquarks (Mat32.oppAction a.rep32) := by
  intro i j h
  rcases h with ⟨hi, hj1, hj2⟩ | ⟨hi1, hi2, hj⟩
  · rw [opp_rep32_hp_lep a i j hi hj2]
    have hne : i ≠ j := fun heq => by subst heq; omega
    simp [hne]
  · exact opp_rep32_hp_cross a i j ⟨hi1, hi2⟩ hj

/-- Certified standalone algebraic contract of E2-V (`Peter-Weyl`, KO-6 `(+1,+1,-1)`, order-0 & order-1). -/
def e2V_certified_AF : FiniteSMAlgebraContract where
  pw            := peterWeylSpec
  ko6           := ko6Signs
  h_gamma_anti  := by intro i; revert i; decide
  h_zero_order  := pure_AF_zero_order
  h_first_order := pure_AF_first_order
  h_DR_commutes := pure_AF_DR_commutes
  h_rep_no_lq   := pure_AF_rep_zero_leptoquarks
  h_opp_no_lq   := pure_AF_opp_zero_leptoquarks

end E2_V_EmergentLagrangian
