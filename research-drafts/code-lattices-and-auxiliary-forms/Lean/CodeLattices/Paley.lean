module

public import CodeLattices.Projected

@[expose] public section
noncomputable section
namespace CodeLattices.Paley
open Matrix Finset Distribution Index Module
variable {p : ℕ} [Fact p.Prime] {κ : Type} [Fintype κ] [DecidableEq κ]

def Q (e : κ ≃ ZMod p) (f : Fin p ≃ ZMod p) : Matrix κ (Fin p) ℤ :=
  Matrix.of fun i j => quadraticChar (ZMod p) (e i-f j)

structure Design (A : Matrix κ (Fin p) ℤ) : Prop where
  cols : ∀ a b, ∑ k, A k a*A k b = (if a=b then (p:ℤ) else 0)-1
  rows : ∀ a b, ∑ k, A a k*A b k = (if a=b then (p:ℤ) else 0)-1
  sums : ∀ a, ∑ k, A k a = 0

theorem design (hp : 5 ≤ p) (e : κ ≃ ZMod p) (f : Fin p ≃ ZMod p) :
    Design (Q e f) := by
  have odd : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  constructor
  · intro a b
    unfold Q
    simp only [of_apply]
    rw [Equiv.sum_comp e (fun i => quadraticChar (ZMod p) (i-f a) *
      quadraticChar (ZMod p) (i-f b))]
    have h := Character.correlation odd (f a) (f b)
    simp only [ZMod.card,Equiv.apply_eq_iff_eq] at h
    linarith
  · intro a b
    let g := f.trans (Equiv.neg (ZMod p))
    have w (i : Fin p) (k : κ) : Q e f k i = quadraticChar (ZMod p) (g i- -e k) := by
      simp [Q,g,sub_eq_add_neg,add_comm]
    simp_rw [w]
    rw [Equiv.sum_comp g (fun i => quadraticChar (ZMod p) (i- -e a) *
      quadraticChar (ZMod p) (i- -e b))]
    have h := Character.correlation odd (-e a) (-e b)
    simp only [ZMod.card,neg_inj,Equiv.apply_eq_iff_eq] at h
    linarith
  intro a
  simp only [Q,of_apply]
  rw [Equiv.sum_comp e (fun i => quadraticChar (ZMod p) (i-f a))]
  exact Character.translate odd _

omit [Fact p.Prime] [DecidableEq κ] [Fintype κ] in
def code (A : Matrix κ (Fin p) ℤ) : AddSubgroup (κ → ZMod p) where
  carrier := {x | ∃ (b : ℤ) (z : Fin p → ℤ), ∀ k, x k = ((b+∑ a, A k a*z a : ℤ):ZMod p)}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro x y ⟨b,z,h⟩ ⟨c,w,g⟩
    refine ⟨b+c,z+w,fun k => ?_⟩
    simp only [Pi.add_apply,h,g,mul_add,sum_add_distrib,Int.cast_add]
    abel
  neg_mem' := by
    rintro x ⟨b,z,h⟩
    refine ⟨-b,-z,fun k => ?_⟩
    simp [h,sum_neg_distrib,add_comm]

omit [DecidableEq κ] [Fintype κ] in
theorem member (A : Matrix κ (Fin p) ℤ) (a : Fin p) :
    (fun k => (A k a:ZMod p)) ∈ code A := by
  refine ⟨0,Pi.single a 1,fun k => ?_⟩
  simp [Pi.single_apply]

theorem represent (A : Matrix κ (Fin p) ℤ) (d : Design A)
    (x : κ → ℤ) (h : (fun k => (x k:ZMod p)) ∈ code A) :
    ∃ (b : ℤ) (z : Fin p → ℤ), ∀ k, x k = b+∑ a, A k a*z a := by
  obtain ⟨b,z,hz⟩ := h
  have t (k : κ) : (p:ℤ) ∣ x k-(b+∑ a, A k a*z a) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub]; exact sub_eq_zero.mpr (hz k)
  choose y hy using t
  refine ⟨b+∑ l, y l,fun a => z a+∑ l, A l a*y l,fun k => ?_⟩
  have g : ∑ a, A k a*(∑ l, A l a*y l) = p*y k - ∑ l, y l := by
    simp only [mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,d.rows,sub_mul,ite_mul,zero_mul,one_mul,sum_sub_distrib,
      sum_ite_eq,mem_univ,ite_true]
  simp only [mul_add,sum_add_distrib,g]
  linarith [hy k]

omit [Fact p.Prime] in
theorem coefficients (A : Matrix κ (Fin p) ℤ) (d : Design A)
    (x : κ → ℤ) (b : ℤ) (z : Fin p → ℤ) (h : ∀ k, x k = b+∑ a, A k a*z a) (a : Fin p) :
    ∑ k, x k*A k a = p*z a-∑ j, z j := by
  simp only [h,add_mul,sum_add_distrib,← mul_sum,d.sums,mul_zero,zero_add,sum_mul]
  rw [sum_comm]
  simp_rw [mul_right_comm (A _ _) (z _) (A _ a)]
  simp only [← sum_mul,d.cols,sub_mul,ite_mul,zero_mul,one_mul,sum_sub_distrib,
    sum_ite_eq',mem_univ,ite_true]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Frame ι)

theorem helperIndex (hp : 5 ≤ p) (e : ↥F.p ≃ ZMod p) (f : Fin p ≃ ZMod p)
    (N : AddSubgroup (ι → ℤ)) (b : Basis ι ℤ N)
    (h : coordinates F N b) (sub : N ≤ ambient F (code (Q e f))) :
    p ≤ N.relIndex (ambient F (code (Q e f))) := by
  let A := Q e f
  have d := design hp e f
  let V : Matrix ι (Fin p) ℤ := Matrix.of fun k a =>
    if hk : k ∈ F.p then A ⟨k,hk⟩ a else 0
  let Y : Matrix ι (Fin p) ℝ := Matrix.of fun k a => V k a
  have v (k : ↥F.p) (a : Fin p) : V k a = A k a := by simp [V,k.property]
  have y (k : ↥F.p) (a : Fin p) : Y k a = (A k a:ℝ) := by simp [Y,v]
  have z (k : ι) (hk : k ∉ F.p) (a : Fin p) : Y k a = 0 := by simp [Y,V,hk]
  apply Projected.helperBound F hp _ _ b h sub V _ Y (fun _ _ => rfl)
  · have g : Minors.mask F.p * Y = Y := by
      ext k a
      rw [Minors.mask,diagonal_mul]
      by_cases t : k ∈ F.p <;> simp [t,z]
    calc
      _ = F.G * (Minors.mask F.p * Y) := by rw [g]
      _ = _ := by rw [← Matrix.mul_assoc,F.primary,g]
  · intro a c
    rw [Matrix.mul_apply,← sum_subset (subset_univ F.p)
      (by intro k _ hk; rw [z k hk,mul_zero]),← sum_attach F.p]
    simp only [transpose_apply,y]
    change (∑ k : ↥F.p, (A k a:ℝ)*A k c) = _
    exact_mod_cast d.cols a c
  · intro i
    let x (k : ↥F.p) : ℤ := (b i).val k
    obtain ⟨l,w,t⟩ := represent A d x (sub (b i).property)
    refine ⟨w,fun a => ?_⟩
    rw [Matrix.mul_apply,← sum_subset (subset_univ F.p)
      (by intro k _ hk; rw [z k hk,mul_zero]),← sum_attach F.p]
    unfold coordinates at h
    simp only [transpose_apply,y,h]
    change (∑ k : ↥F.p, (x k:ℝ)*A k a) = _
    exact_mod_cast coefficients A d x l w t a
  intro a
  change project F.p p (V.col a) ∈ code A
  have t : project F.p p (V.col a) = fun k : ↥F.p => (A k a : ZMod p) := by
    ext k
    change (V k a : ZMod p) = _
    rw [v]
  rw [t]
  exact member A a
end CodeLattices.Paley
