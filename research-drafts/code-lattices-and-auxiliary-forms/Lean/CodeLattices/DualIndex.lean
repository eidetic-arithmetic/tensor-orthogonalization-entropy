module

public import CodeLattices.Ordinary
public import CodeLattices.Index

@[expose] public section
noncomputable section
namespace CodeLattices.DualIndex
open Matrix Finset Ordinary

def lattice {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :=
  (toLin' A).range.toAddSubgroup

theorem determinant {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (h : A.det ≠ 0) : (lattice A).index = A.det.natAbs := by
  let f := toLin' A
  let e := LinearEquiv.ofInjective f (mulVec_injective_of_det_ne_zero h)
  have t := Submodule.natAbs_det_equiv f.range e
  change (LinearMap.det f).natAbs = (lattice A).index at t
  rw [← t,LinearMap.det_toLin']

variable {p : ℕ} [Fact p.Prime] (F : Frame p) (o : Fin p)

/-- Omit one projected axis and use its coordinate for the extra line. -/
def W : Matrix (Fin p) (Fin p) ℤ :=
  Matrix.of fun a i => if a=o then F.b i else F.z i a-F.z i o

def U : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun a i => (if a=o then (F.b i:ℝ) else F.x i a)/F.c i

def Z := (Int.castRingHom ℝ).mapMatrix (W F o)ᵀ

theorem zero (i : Fin p) : ∑ a, F.x i a = 0 := by
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  apply mul_left_cancel₀ pp.ne'
  rw [mul_zero,mul_sum]
  simp_rw [F.center]
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Int.cast_sum,sub_self]

theorem inverse : Z F o * U F o = 1 := by
  ext i j
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have w (a : Fin p) : Z F o i a * U F o a j =
      ((F.x i a-F.x i o)*F.x j a +
      (if a=o then (F.b i:ℝ)*F.b j else 0))/F.c j := by
    change ((W F o a i:ℤ):ℝ) * U F o a j = _
    by_cases h : a=o
    · simp [W,U,h,mul_div_assoc]
    have g : (F.z i a:ℝ)-F.z i o = F.x i a-F.x i o := by
      apply mul_left_cancel₀ pp.ne'
      rw [mul_sub,mul_sub (p:ℝ) (F.x i a),F.center,F.center]
      ring
    simp [W,U,h,g,mul_div_assoc]
  rw [Matrix.mul_apply,sum_congr rfl (fun a _ => w a),← sum_div,sum_add_distrib,
    sum_ite_eq',ite_eq_left (mem_univ _),Matrix.one_apply]
  simp only [sub_mul,sum_sub_distrib,← mul_sum,zero,F.orth]
  by_cases h : i=j
  · subst j; simp [(F.pos i).ne']
  simp [h]

theorem nonsingular : (W F o).det ≠ 0 := by
  have h := det_ne_zero_of_left_inverse (mul_eq_one_comm.mp (inverse F o))
  rw [Z,← RingHom.map_det,det_transpose] at h
  exact fun e => h (by rw [e,map_zero])

theorem included : lattice (W F o)ᵀ ≤ relations F := by
  rintro d ⟨y,hy⟩
  have e : Z F o *ᵥ (fun a => (y a:ℝ)) = fun i => (d i:ℝ) := by
    rw [← hy]
    ext i
    change (∑ a, ((W F o a i:ℤ):ℝ)*(y a:ℝ)) = ((∑ a, W F o a i*y a : ℤ):ℝ)
    simp
  have t (a : Fin p) :
      ∑ i, (d i:ℝ)*(if a=o then (F.b i:ℝ) else F.x i a)/F.c i = y a := by
    have g := congrArg (fun v => U F o *ᵥ v) e
    rw [mulVec_mulVec,mul_eq_one_comm.mp (inverse F o),one_mulVec] at g
    have l := congrFun g.symm a
    simpa only [mulVec,dotProduct,U,of_apply,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using l
  rintro (_|a)
  · exact ⟨y o,by simpa [v] using (t o).symm⟩
  by_cases h : a=o
  · subst a
    let f (j : Fin p) := ∑ i, (d i:ℝ)*F.x i j/F.c i
    have l : ∑ j, f j = 0 := by
      unfold f
      rw [sum_comm]
      simp [← sum_div,← mul_sum,zero]
    rw [← sum_erase_add _ _ (mem_univ o)] at l
    have r : ∑ j ∈ univ.erase o, f j = ((∑ j ∈ univ.erase o, y j : ℤ):ℝ) := by
      rw [Int.cast_sum]
      exact sum_congr rfl fun j hj => by simpa [f,(mem_erase.mp hj).1] using t j
    exact ⟨-∑ j ∈ univ.erase o, y j,by rw [Int.cast_neg,← r]; change _ = f o; linarith⟩
  exact ⟨y a,by simpa [v,h] using (t a).symm⟩

theorem lower : 2^(p-2) ≤ (lattice (W F o)).index := by
  have h := nonsingular F o
  have d := AddSubgroup.index_dvd_of_le (included F o)
  rw [determinant _ (by rw [det_transpose]; exact h),det_transpose] at d
  have pos := Int.natAbs_pos.mpr h
  let := AddSubgroup.index_ne_zero_iff_finite.mp (show (relations F).index ≠ 0 from
    fun e => by rw [e,zero_dvd_iff] at d; exact pos.ne' d)
  rw [determinant _ h]
  exact (ordinary F).trans (Nat.le_of_dvd pos d)
end CodeLattices.DualIndex
