module

public import CodeLattices.Moduli
public import CodeLattices.Projected

@[expose] public section
noncomputable section
namespace CodeLattices.Rounding
open Matrix Finset Distribution Geometry Module Index Construction
variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Frame ι)

def error (B : ℝ) (j : ι) (k : ℤ) (v : ι → ℤ) (l : ι) :=
  (if l=j then k*B else 0) - ∑ i, F.A l i * v i

def minimum (B : ℝ) := ∀ j ∈ F.p, ∀ (k : ℤ) (v : ι → ℤ),
    (∀ l ∈ F.p, error F B j k v l = 0) ∨
    B-1 ≤ ∑ l ∈ F.p, error F B j k v l ^ 2

theorem tests {m : ℕ} (C : AddSubgroup (↥F.p → ZMod m))
    (N : AddSubgroup (ι → ℤ)) (b : Basis ι ℤ N)
    (h : coordinates F N b) (sub : N ≤ ambient F C)
    (mn : Moduli.minimumAt F C ((m:ℤ)^2-1)) : minimum F ((m:ℝ)^2) := by
  intro j hj k v
  let u : ↥F.p → ℤ := Pi.single ⟨j,hj⟩ (k*(m:ℤ)^2)
  let w := ∑ i, v i • (b i).val
  let x (l : ↥F.p) := u l - w l
  have mem : x ∈ Construction.lattice C := by
    have z : u ∈ Construction.lattice C := by
      apply axes_le
      apply (axes _).mpr
      refine ⟨Pi.single ⟨j,hj⟩ (k*m),fun l => ?_⟩
      by_cases n : l = ⟨j,hj⟩ <;> simp [u,n]; ring
    have a : w ∈ ambient F C := sub (N.sum_mem fun i _ => N.zsmul_mem (b i).property _)
    exact (Construction.lattice C).sub_mem z (show (fun i : ↥F.p => w i) ∈
      Construction.lattice C from a)
  have e (l : ↥F.p) : error F ((m:ℝ)^2) j k v l = (x l:ℝ) := by
    unfold coordinates at h
    simp only [error,h,x,w,u,Finset.sum_apply,Pi.single_apply,Subtype.ext_iff,
      zsmul_eq_mul,Int.cast_sub,Int.cast_sum]
    by_cases ne : l.val=j <;> simp [ne,mul_comm]
  by_cases z : x = 0
  · left
    intro l hl
    simpa [z] using e ⟨l,hl⟩
  right
  rw [← sum_attach F.p]
  simp_rw [e]
  have t := Construction.minimum C mn x mem z
  unfold lengthSq at t
  exact_mod_cast t

theorem compression (v : ι → ℝ) :
    ∑ l ∈ F.p, (∑ i, F.A l i*v i)^2 ≤ ∑ i, F.c i*(v i)^2 := by
  have t := F.helper.dotProduct_mulVec_nonneg (F.A *ᵥ v)
  rw [star_trivial,Matrix.sub_mulVec,dotProduct_sub] at t
  have e : (F.A *ᵥ v) ⬝ᵥ F.G *ᵥ F.A *ᵥ v = ∑ i, F.c i*(v i)^2 := by
    rw [← vecMul_transpose,← dotProduct_mulVec,vecMul_transpose]
    simp only [mulVec_mulVec,← Matrix.mul_assoc,F.orth]
    simp [dotProduct,mulVec_diagonal,sq,mul_left_comm]
  have g : (F.A *ᵥ v) ⬝ᵥ Minors.mask F.p *ᵥ F.A *ᵥ v =
      ∑ l ∈ F.p, (∑ i, F.A l i*v i)^2 := by
    simp only [dotProduct,Minors.mask,mulVec_diagonal,ite_mul,one_mul,zero_mul,mul_ite,
      mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,sq]
    rfl
  rw [e,g] at t
  exact sub_nonneg.mp t

theorem reconstruct (j : ι) (hj : j ∈ F.p) (l : ι) :
    ∑ i, F.A l i*(F.A j i/F.c i) = if l=j then 1 else 0 := by
  have e := congrArg (fun M : Matrix ι ι ℝ => M * Minors.mask F.p) (Projected.inverse F)
  rw [Matrix.mul_assoc,Matrix.mul_assoc F.Aᵀ,F.primary,Matrix.one_mul,← Matrix.mul_assoc] at e
  have t := congrArg (fun M : Matrix ι ι ℝ => M l j) e
  rw [Minors.maskR,ite_eq_left hj,Matrix.mul_apply] at t
  simp only [mul_diagonal,transpose_apply,Minors.mask,diagonal_apply] at t
  have g : (if l=j then (if l ∈ F.p then (1:ℝ) else 0) else 0) =
      if l=j then 1 else 0 := by split <;> simp_all
  rw [← g,← t]
  apply sum_congr rfl
  intro i _
  ring

theorem energy (B : ℝ) (mn : minimum F B) (j : ι) (hj : j ∈ F.p)
    (k : ℤ) (v : ι → ℤ) (nz : ¬∀ l ∈ F.p, error F B j k v l = 0) :
    B-1 ≤ ∑ i, F.c i * (k*B*(F.A j i/F.c i) - (v i:ℝ))^2 := by
  refine ((mn j hj k v).resolve_left nz).trans ?_
  have g (l : ι) : error F B j k v l =
      ∑ i, F.A l i*(k*B*(F.A j i/F.c i) - (v i:ℝ)) := by
    unfold error
    simp only [mul_sub,sum_sub_distrib]
    simp_rw [mul_left_comm (F.A l _) ((k:ℝ)*B),← mul_sum,reconstruct F j hj]
    split <;> simp
  simp_rw [g]
  exact compression F _

theorem combination (S : Finset ι) (y : ι → ℝ) (w : ℝ)
    (orth : ∀ i ∈ S, ∀ j ∈ S, dot F i j = if i=j then w else 0) :
    ∑ l ∈ F.p, (∑ i ∈ S, F.A l i*y i)^2 = w * ∑ i ∈ S, y i ^ 2 := by
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  have e (j : ι) (hj : j ∈ S) :
      ∑ l ∈ F.p, F.A l j*y j*(F.A l i*y i) =
        (if i=j then w else 0)*(y i*y j) := by
    rw [← orth i hi j hj,dot,sum_mul]
    apply sum_congr rfl
    intro l _
    ring
  rw [sum_congr rfl e]
  simp [ite_mul,hi]

theorem cap (B : ℤ) (hb : 4 ≤ B) (mn : minimum F B) (j : ι) (hj : j ∈ F.p)
    (S : Finset ι)
    (orth : ∀ i ∈ S, ∀ k ∈ S, dot F i k = if i=k then (B:ℝ)-1 else 0) :
    ∑ i ∈ S, F.A j i ^ 2 ≤ (B:ℝ)-2 := by
  choose Z hz using F.intA
  let v (i : ι) := if i ∈ S then Z j i else 0
  let a (l : ι) := ∑ i ∈ S, F.A l i*F.A j i
  let r := ∑ i ∈ S, F.A j i ^ 2
  have e (l : ι) : error F B j 1 v l = (if l=j then (B:ℝ) else 0)-a l := by
    simp only [error,Int.cast_one,one_mul,v,a,apply_ite ((↑) : ℤ → ℝ),
      Int.cast_zero,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,hz]
  have t : a j = r := by simp only [a,r,sq]
  have g : ∑ l ∈ F.p, error F B j 1 v l ^ 2 = (B:ℝ)^2-(B+1)*r := by
    simp_rw [e,sub_sq,sum_add_distrib,sum_sub_distrib]
    have q : ∑ l ∈ F.p, a l ^ 2 = ((B:ℝ)-1)*r := combination F S (F.A j) _ orth
    rw [q]
    simp only [ite_pow,zero_pow (by decide : 2 ≠ 0),mul_ite,mul_zero,ite_mul,zero_mul,
      sum_ite_eq',ite_eq_left hj,t]
    ring
  have lo : (4:ℝ) ≤ B := by exact_mod_cast hb
  have lt : r < (B:ℝ)-1 := by
    by_contra! l
    have b := mul_le_mul_of_nonneg_left l (show 0 ≤ (B:ℝ)+1 by linarith)
    rcases mn j hj 1 v with h|h
    · have q := h j hj
      rw [e,ite_eq_left rfl,t] at q
      have z := sum_nonneg (s := F.p) (fun k _ => sq_nonneg (error F B j 1 v k))
      nlinarith
    nlinarith
  have w : r = (↑(∑ i ∈ S, Z j i ^ 2 : ℤ):ℝ) := by simp only [r,hz,Int.cast_sum,Int.cast_pow]
  change r ≤ _
  rw [w] at lt ⊢
  have z : ∑ i ∈ S, Z j i ^ 2 < B-1 := by exact_mod_cast lt
  exact_mod_cast (show ∑ i ∈ S, Z j i ^ 2 ≤ B-2 by omega)
end CodeLattices.Rounding
