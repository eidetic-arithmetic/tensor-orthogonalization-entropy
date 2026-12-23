module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Lemma 5.1. Select a nonsingular minor over the residue field.
Clear only denominators prime to p, so the minor lifts to characteristic zero. -/
noncomputable section
namespace CodeLattices.Reduction
open Matrix Module
variable {n : Type} [Fintype n] [DecidableEq n] {F : Type} [Field F]

omit [DecidableEq n] in
theorem minor (A : Matrix n n F) :
    ∃ r c : Fin A.rank → n, IsUnit (A.submatrix r c) := by
  classical
  obtain ⟨I,c,hc,sc,ic⟩ := exists_linearIndependent' F A.col
  let := Fintype.ofInjective c hc
  have ci : Fintype.card I = A.rank := by
    rw [A.rank_eq_finrank_span_cols, ← sc]
    exact linearIndependent_iff_card_eq_finrank_span.mp ic
  let B := A.submatrix id c
  have rb : B.rank = A.rank := by
    rw [B.rank_eq_finrank_span_cols, A.rank_eq_finrank_span_cols, ← sc]
    rfl
  obtain ⟨J,r,hr,sr,ir⟩ := exists_linearIndependent' F B.row
  let := Fintype.ofInjective r hr
  have cj : Fintype.card J = A.rank := by
    rw [← rb, B.rank_eq_finrank_span_row, ← sr]
    exact linearIndependent_iff_card_eq_finrank_span.mp ir
  let u := Fintype.equivOfCardEq ((Fintype.card_fin A.rank).trans cj.symm)
  let v := Fintype.equivOfCardEq ((Fintype.card_fin A.rank).trans ci.symm)
  refine ⟨r ∘ u, c ∘ v, mulVec_surjective_iff_isUnit.mp
    (mulVec_surjective_iff_rank_eq_card.mpr ?_)⟩
  change ((B.submatrix r id).submatrix u v).rank = _
  rw [rank_submatrix, Fintype.card_fin, ← rb, rank_eq_finrank_span_row,
    B.rank_eq_finrank_span_row, ← sr]
  rfl

variable {p : ℕ} [Fact p.Prime]

def castTo (R : Type) [CommRing R] : Matrix n n ℤ →+* Matrix n n R :=
  (Int.castRingHom R).mapMatrix

theorem rankReduction (M : Matrix n n ℤ) :
    (castTo (ZMod p) M).rank ≤ (castTo ℚ M).rank := by
  obtain ⟨r,c,h⟩ := minor (castTo (ZMod p) M)
  let D := M.submatrix r c
  have hdet : (Int.castRingHom (ZMod p)) D.det ≠ 0 := by
    rw [RingHom.map_det]
    exact ((isUnit_iff_isUnit_det _).mp h).ne_zero
  have hn : D.det ≠ 0 := fun e => hdet (by rw [e,map_zero])
  have hu : IsUnit ((castTo ℚ M).submatrix r c) := by
    apply (isUnit_iff_isUnit_det _).mpr
    change IsUnit (((Int.castRingHom ℚ).mapMatrix D).det)
    rw [← RingHom.map_det, isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr hn
  have bound := (castTo ℚ M).rank_submatrix_le r c
  rwa [rank_of_isUnit _ hu, Fintype.card_fin] at bound

def Lifts (U : Matrix n n ℚ) (V : Matrix n n (ZMod p)) : Prop :=
  ∃ (d : ℕ) (M : Matrix n n ℤ), (d : ZMod p) ≠ 0 ∧
    castTo ℚ M = (d : ℚ) • U ∧ castTo (ZMod p) M = (d : ZMod p) • V

variable {U U' : Matrix n n ℚ} {V V' : Matrix n n (ZMod p)}

theorem Lifts.rank (h : Lifts U V) : V.rank ≤ U.rank := by
  obtain ⟨d,M,hd,hq,hp⟩ := h
  have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun e => hd (by rw [e,Nat.cast_zero]))
  have b := rankReduction (p := p) M
  rwa [hq,hp,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hd),
    rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hd')] at b

theorem Lifts.add (h : Lifts U V) (h' : Lifts U' V') : Lifts (U+U') (V+V') := by
  obtain ⟨d,M,hd,hq,hp⟩ := h
  obtain ⟨e,N,he,eq,ep⟩ := h'
  refine ⟨d*e, e • M + d • N, by rw [Nat.cast_mul]; exact mul_ne_zero hd he, ?_, ?_⟩
  · rw [map_add, map_nsmul, map_nsmul, hq, eq, ← Nat.cast_smul_eq_nsmul ℚ,
      ← Nat.cast_smul_eq_nsmul ℚ d,smul_smul,smul_smul,Nat.cast_mul,smul_add,mul_comm (e : ℚ)]
  · rw [map_add, map_nsmul, map_nsmul, hp, ep, ← Nat.cast_smul_eq_nsmul (ZMod p),
      ← Nat.cast_smul_eq_nsmul (ZMod p) d,smul_smul,smul_smul,Nat.cast_mul,smul_add,
      mul_comm (e : ZMod p)]

theorem ratio {a b : ℕ} (hb : b ≠ 0) (h : multiplicity p b < multiplicity p a)
    (M : Matrix n n ℤ) : Lifts (((a : ℚ) / b) • castTo ℚ M) (0 : Matrix n n (ZMod p)) := by
  let k := multiplicity p b
  obtain ⟨d,hd⟩ := (multiplicity_dvd_iff (p := p) k b).mpr (Or.inr le_rfl)
  obtain ⟨e,he⟩ := (multiplicity_dvd_iff (p := p) (k+1) a).mpr (Or.inr h)
  have hdp : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    rintro ⟨j,hj⟩
    apply pow_succ_multiplicity_not_dvd (p := p) hb
    exact ⟨j, by change b = p ^ (k+1) * j; rw [hd,hj,pow_succ,mul_assoc]⟩
  refine ⟨d,(p*e) • M,hdp,?_,?_⟩
  · rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
    congr 1
    rw [← mul_div_assoc,eq_div_iff hbq]
    exact_mod_cast (show p*e*b = d*a by rw [hd,he,pow_succ]; ring)
  · rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),Nat.cast_mul,
        ZMod.natCast_self,zero_mul,zero_smul,smul_zero]

theorem leftover {a : ℕ} (ha : a ≠ 0) (hp : 0 < multiplicity p a)
    (X : Matrix n n ℤ) (s : Finset ℕ) (Y : ℕ → Matrix n n ℤ)
    (hs : ∀ b ∈ s, b ≠ 0 ∧ multiplicity p b < multiplicity p a)
    (R : Matrix n n ℚ)
    (hR : R = 1 - (a : ℚ)⁻¹ • castTo ℚ X -
      ∑ b ∈ s, (b : ℚ)⁻¹ • castTo ℚ (Y b)) :
    (castTo (ZMod p) X).rank ≤ R.rank := by
  have hv : Lifts (∑ b ∈ s, ((a : ℚ) / b) • castTo ℚ (Y b)) (0 : Matrix n n (ZMod p)) := by
    induction s using Finset.induction_on generalizing R with
    | empty => exact ⟨1,0,by simp,by simp,by simp⟩
    | @insert b s hb ih =>
      rw [Finset.sum_insert hb]
      have h := hs b (Finset.mem_insert_self _ _)
      have h' := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)) _ rfl
      simpa only [zero_add] using (ratio h.1 h.2 (Y b)).add h'
  have ax : Lifts (castTo ℚ X) (castTo (ZMod p) X) := ⟨1,X,by simp,by simp,by simp⟩
  have az : (a : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.multiplicity_dvd_of_ne_zero hp.ne')
  have c : Lifts ((a : ℚ) • (-1 : Matrix n n ℚ)) (0 : Matrix n n (ZMod p)) := by
    refine ⟨1, a • (-1 : Matrix n n ℤ),by simp,?_,?_⟩
    · rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, map_neg,map_one,Nat.cast_one,one_smul]
    · rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),az,zero_smul,smul_zero]
  have h := ((ax.add hv).add c).rank
  have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have e : -(a : ℚ) • R = castTo ℚ X +
      (∑ b ∈ s, ((a : ℚ) / b) • castTo ℚ (Y b)) + (a : ℚ) • (-1 : Matrix n n ℚ) := by
    rw [hR, neg_smul, smul_sub,smul_sub,smul_smul,mul_inv_cancel₀ haq,
      one_smul, Finset.smul_sum, smul_neg]
    simp_rw [smul_smul,div_eq_mul_inv]
    abel
  rw [add_zero,add_zero,← e,rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr haq))] at h
  exact h

omit [DecidableEq n] in
theorem gramRank {m : Type} [Fintype m] (A : Matrix n m F)
    (h : A.rank = Fintype.card m) : (A * Aᵀ).rank = Fintype.card m := by
  have b := rank_mul_ge A Aᵀ
  rw [rank_transpose,h] at b
  have u := rank_mul_le_left A Aᵀ
  omega
end CodeLattices.Reduction
