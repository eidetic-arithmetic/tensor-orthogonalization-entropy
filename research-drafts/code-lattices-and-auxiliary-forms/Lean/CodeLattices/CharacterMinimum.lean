module

public import CodeLattices.Completion

@[expose] public section
noncomputable section
namespace CodeLattices.CharacterMinimum
open Finset Paley Construction
variable {p : ℕ}

theorem variance (z : Fin p → ℤ) (a b : Fin p) (ne : z a ≠ z b) :
    (p:ℤ)-1 ≤ p*(∑ i, z i ^ 2) - (∑ i, z i)^2 := by
  let f (i : Fin p) := if z i = z a then (1:ℤ) else 0
  have u : 0 < ∑ i, f i := sum_pos' (fun i _ => by unfold f; split <;> norm_num)
    ⟨a,mem_univ _,by simp [f]⟩
  have w : 0 < ∑ i, (1-f i) := sum_pos' (fun i _ => by unfold f; split <;> norm_num)
    ⟨b,mem_univ _,by simp [f,Ne.symm ne]⟩
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at w
  have g (i j : Fin p) : f i + f j - 2*f i*f j ≤ z i ^ 2 + z j ^ 2 - 2*z i*z j := by
    by_cases h : z i = z j
    · unfold f; rw [h]; split <;> nlinarith
    have t : 0 < (z i-z j)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    have r : 1 ≤ (z i-z j)^2 := by omega
    unfold f; split_ifs <;> nlinarith
  have t := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => g i j))
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at t
  nlinarith [mul_nonneg (show 0 ≤ (∑ i, f i)-1 by omega)
    (show 0 ≤ (p:ℤ)-(∑ i, f i)-1 by omega)]

theorem norm (A : Matrix (Fin p) (Fin p) ℤ) (d : Design A)
    (x : Fin p → ℤ) (b : ℤ) (z : Fin p → ℤ) (h : ∀ k, x k = b+∑ a, A k a*z a) :
    lengthSq x = p*b^2 + (p*(∑ i, z i^2) - (∑ i, z i)^2) := by
  have e : ∑ k, x k = p*b := by
    simp_rw [h,sum_add_distrib]
    rw [sum_comm (f := fun k a => A k a*z a)]
    simp [← sum_mul,d.sums]
  have g (k : Fin p) : x k^2 = x k*b + ∑ a, x k*A k a*z a := by
    simp only [mul_assoc,← mul_sum,← mul_add,← h,sq]
  simp only [lengthSq,g,sum_add_distrib,← sum_mul,e]
  rw [sum_comm]
  simp only [← sum_mul,coefficients A d x b z h,sub_mul,sum_sub_distrib]
  simp only [mul_assoc,
    ← mul_sum,sq]

variable [Fact p.Prime]

theorem minimum (hp : 5 ≤ p) (e : Fin p ≃ ZMod p) :
    IsLeast {r : ℤ | ∃ x ∈ lattice (code (Q e e)), x ≠ 0 ∧ lengthSq x = r} ((p:ℤ)-1) := by
  let o : Fin p := ⟨0,by omega⟩
  have d := design hp e e
  have s (k : Fin p) : ∑ i, Q e e k i = 0 := by
    let g := e.trans (Equiv.subLeft (e k))
    exact (g.sum_comp (quadraticChar (ZMod p))).trans
      (quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega))
  constructor
  · have a : lengthSq (fun k => Q e e k o) = (p:ℤ)-1 := by
      simpa [lengthSq,sq] using d.cols o o
    refine ⟨_,member (Q e e) o,?_,a⟩
    intro he
    rw [he] at a
    simp [lengthSq] at a
    omega
  rintro _ ⟨x,hx,ne,rfl⟩
  obtain ⟨b,z,h⟩ := represent _ d x hx
  rw [norm _ d x b z h]
  by_cases t : ∀ i, z i = z o
  · have g : b ≠ 0 := by
      intro v
      apply ne
      ext k
      rw [h,v]
      simp [t,← sum_mul,s]
    have r : 0 < b^2 := sq_pos_of_ne_zero g
    have u : (p:ℤ) ≤ p*b^2 := le_mul_of_one_le_right (by omega) (by omega)
    simp only [t,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    nlinarith
  push Not at t
  obtain ⟨i,hi⟩ := t
  exact le_add_of_nonneg_of_le (by positivity) (variance z i o hi)

open Matrix Completion

theorem cardinal (hp : 5 ≤ p) (e : Fin p ≃ ZMod p) :
    Nat.card (code (Q e e)) = p^((p+1)/2) := by
  let A := Q e e
  obtain ⟨g,s,r⟩ := attain hp e
  have t := congrArg Matrix.det g
  rw [det_mul,det_transpose,det_smul,det_one,mul_one,← sq,Fintype.card_option,
    Fintype.card_fin] at t
  have v : (frame A).det.natAbs ^ 2 = p^(p+1) := by
    simpa [A,Int.natAbs_pow] using congrArg Int.natAbs t
  have pp : 0 < p := by omega
  have nz : (frame A).det ≠ 0 := by
    intro h
    rw [h] at v
    simp at v
    exact (ne_of_gt (by positivity : 0 < p^(p+1))) v.symm
  have sur : Function.Surjective (Completion.restrict (p := p)) := by
    intro x
    choose y hy using fun i => ZMod.intCast_surjective (x i)
    exact ⟨fun i => i.elim 0 y,funext fun i => hy i⟩
  have m := AddSubgroup.relIndex_mul_index s
  rw [r,DualIndex.determinant _ nz,Completion.ambient,AddSubgroup.index_comap_of_surjective _ sur] at m
  have l := (code A).index_mul_card
  simp at l
  have u : (frame A).det.natAbs * Nat.card (code A) = p^(p+1) := by
    rw [← m,mul_assoc,l,pow_succ,mul_comm]
  have d : 0 < (frame A).det.natAbs := Int.natAbs_pos.mpr nz
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨k,h⟩ := odd
  apply Nat.pow_left_injective (by decide : 2 ≠ 0)
  change Nat.card (code A)^2 = (p^((p+1)/2))^2
  rw [Nat.eq_of_mul_eq_mul_left d (u.trans (by rw [← v,sq])),v,← pow_mul,
    show (p+1)/2*2 = p+1 by omega]

open Polynomial

theorem roots (hp : 5 ≤ p) (e : Fin p ≃ ZMod p) (x : Fin p → ZMod p)
    (hx : x ∈ code (Q e e)) (ne : x ≠ 0) :
    (univ.filter fun i => x i = 0).card ≤ p/2 := by
  obtain ⟨b,z,h⟩ := hx
  let P : (ZMod p)[X] := C (b:ZMod p) + ∑ i, C (z i:ZMod p)*(X-C (e i))^(p/2)
  have d : P.natDegree ≤ p/2 := by
    apply natDegree_add_le_of_degree_le
    · simp
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    simp [natDegree_pow]
  have g (i : Fin p) : P.eval (e i) = x i := by
    have odd : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    rw [h]
    simp only [Q,of_apply,Int.cast_add,Int.cast_sum,Int.cast_mul,quadraticChar_eq_pow_of_char_ne_two' odd,ZMod.card]
    simp [P,eval_finsetSum,mul_comm]
  by_contra! t
  let S := univ.filter fun i => x i = 0
  have r := P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (f := fun i : ↥S => e i.val) (e.injective.comp Subtype.val_injective)
    (fun i => (g i).trans (mem_filter.mp i.property).2)
    (by rw [Fintype.card_coe]; exact d.trans_lt t)
  apply ne
  ext i
  rw [← g,r,eval_zero,Pi.zero_apply]

theorem distance (hp : 5 ≤ p) (e : Fin p ≃ ZMod p) :
    IsLeast {r : ℕ | ∃ x ∈ code (Q e e), x ≠ 0 ∧
      (univ.filter fun i => x i ≠ 0).card = r} ((p+1)/2) := by
  classical
  have part (x : Fin p → ZMod p) :
      (univ.filter fun i => x i = 0).card + (univ.filter fun i => x i ≠ 0).card = p := by
    simpa using card_filter_add_card_filter_not (s := univ) (fun i => x i = 0)
  constructor
  · obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin p)))
      (n := p/2) (by simp; omega)
    let f (x : ↥(code (Q e e))) (i : ↥S) := x.val i.val
    have u : Fintype.card (↥S → ZMod p) < Fintype.card ↥(code (Q e e)) := by
      rw [← Nat.card_eq_fintype_card (α := ↥(code (Q e e))),cardinal hp e,
        Fintype.card_fun,Fintype.card_coe,hs,ZMod.card]
      have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
      obtain ⟨k,h⟩ := odd
      exact pow_lt_pow_right₀ (by omega) (by omega)
    obtain ⟨x,y,ne,g⟩ := Fintype.exists_ne_map_eq_of_card_lt f u
    have h := (code (Q e e)).sub_mem x.property y.property
    have v : x.val-y.val ≠ 0 := sub_ne_zero.mpr (fun w => ne (Subtype.ext w))
    have lo : S ⊆ univ.filter fun i => (x.val-y.val) i = 0 := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,sub_eq_zero.mpr (congrFun g ⟨i,hi⟩)⟩
    refine ⟨_,h,v,?_⟩
    have a := roots hp e _ h v
    have b := card_le_card lo
    have r := part (x.val-y.val)
    omega
  rintro _ ⟨x,h,ne,rfl⟩
  have t := roots hp e x h ne
  have r := part x
  omega
end CodeLattices.CharacterMinimum
