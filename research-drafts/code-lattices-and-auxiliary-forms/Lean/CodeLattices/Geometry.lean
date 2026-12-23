module

public import CodeLattices.Binary

@[expose] public section
noncomputable section
namespace CodeLattices.Geometry
open Matrix Finset Distribution Minors
variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Frame ι)

def dot (i j : ι) := ∑ k ∈ F.p, F.A k i*F.A k j

theorem self (i : ι) : dot F i i = q F i*F.c i := by
  simp only [dot,Distribution.length,sq]

theorem rows (k : ι) (hk : k ∈ F.p) : ∑ i, F.A k i ^ 2/F.c i = 1 := by
  let R := diagonal (fun i => (F.c i)⁻¹)
  have r : R * diagonal F.c = 1 := by
    rw [diagonal_mul_diagonal]
    simp [fun i => (F.pos i).ne',diagonal_one]
  have g : F.A * R * F.Aᵀ * F.G = 1 := by
    have e : F.A * R * F.Aᵀ * F.G * F.A = F.A := by
      rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc F.Aᵀ,F.orth,
        Matrix.mul_assoc,r,Matrix.mul_one]
    have h := congrArg (fun X : Matrix ι ι ℝ => X * F.A⁻¹) e
    rw [Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (nonsingular F)),
      Matrix.mul_one] at h
    exact h
  have e := congrArg (fun X : Matrix ι ι ℝ => X * mask F.p) g
  rw [Matrix.mul_assoc,F.primary,Matrix.one_mul] at e
  have h := congrArg (fun X : Matrix ι ι ℝ => X k k) e
  rw [maskR,ite_eq_left hk,Matrix.mul_apply] at h
  simp only [R,mul_diagonal,transpose_apply,mask,diagonal_apply_eq,ite_eq_left hk] at h
  rw [← h]
  apply sum_congr rfl
  intro i _
  rw [div_eq_mul_inv]; ring

theorem perpendicular (i j : ι) (ne : i ≠ j)
    (small : ((1-q F i)*F.c i)*((1-q F j)*F.c j) < 1) : dot F i j = 0 := by
  let H := diagonal F.c * (1-kernel F)
  have ps : H.PosSemidef := otherPos F
  have e := (ps.submatrix ![i,j]).det_nonneg
  rw [det_fin_two] at e
  simp only [submatrix_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at e
  have symm : H j i = H i j := by simpa using ps.isHermitian.apply i j
  have d (a : ι) : H a a = (1-q F a)*F.c a := by simp [H,q,mul_comm]
  have v : H i j = -dot F i j := by
    unfold H
    rw [Matrix.mul_sub,Matrix.mul_one,gram,Matrix.sub_apply,diagonal_apply_ne _ ne,
      zero_sub,Matrix.mul_apply]
    simp only [dot,maskR,transpose_apply,ite_mul,zero_mul,← sum_filter,
      filter_mem_eq_inter,univ_inter]
  rw [symm,d,d,v] at e
  choose Z hz using F.intA
  have z : dot F i j = ((∑ k ∈ F.p, Z k i*Z k j : ℤ) : ℝ) := by
    simp only [dot,hz,Int.cast_sum,Int.cast_mul]
  by_contra n
  have t : (1:ℝ) ≤ dot F i j ^ 2 := by
    rw [z] at n ⊢
    have u : ∑ k ∈ F.p, Z k i*Z k j ≠ 0 := by exact_mod_cast n
    have := sq_pos_of_ne_zero u
    exact_mod_cast (show 1 ≤ (∑ k ∈ F.p, Z k i*Z k j)^2 by omega)
  nlinarith

omit [DecidableEq ι] in
theorem capacity {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ)
    (h : ∀ i j, ∃ z : ℤ, A i j = z) (e : Aᵀ * A = (2:ℝ) • (1 : Matrix κ κ ℝ)) :
    Fintype.card κ ≤ 2 * (Fintype.card ι / 2) := by
  have b := (rank_mul_le_right Aᵀ A).trans A.rank_le_card_height
  rw [e,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
    rank_one] at b
  by_cases w : Fintype.card κ = Fintype.card ι
  · let f := Fintype.equivOfCardEq w
    let M := A.submatrix f id
    have g : Mᵀ * M = Aᵀ * A := by
      ext i j
      simp only [Matrix.mul_apply,transpose_apply,M,submatrix_apply,id_eq]
      exact Equiv.sum_comp f (fun l => A l i*A l j)
    obtain ⟨z,hz⟩ := integralDet (M := M) (fun i j => h (f i) j)
    have t := congrArg Matrix.det (g.trans e)
    rw [det_mul,det_transpose,hz,det_smul,det_one,mul_one,← sq] at t
    have u : z^2 = (2:ℤ)^Fintype.card κ := by exact_mod_cast t
    have m := congrArg (multiplicity (2:ℤ)) u
    rw [multiplicity_pow Int.prime_two,multiplicity_pow_self_of_prime Int.prime_two] at m
    omega
  omega
end CodeLattices.Geometry
