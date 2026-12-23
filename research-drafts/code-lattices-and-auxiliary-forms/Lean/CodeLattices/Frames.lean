module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace CodeLattices.Frames
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Theorem 7.1. Membership of twice a vector in the image lattice of
an integral frame of squared length four is a parity test. -/
theorem parity (U : Matrix n n ℤ) (frame : Uᵀ * U = (4:ℤ) • (1 : Matrix n n ℤ))
    (z : n → ℤ) : (∃ y, U *ᵥ y = (2:ℤ) • z) ↔ ∀ i, 2 ∣ (Uᵀ *ᵥ z) i := by
  have det := congrArg Matrix.det frame
  rw [det_mul,det_transpose,det_smul,det_one,mul_one] at det
  have nz : Uᵀ.det ≠ 0 := by
    rw [det_transpose]
    intro e
    rw [e,zero_mul] at det
    exact (pow_ne_zero _ (by decide : (4:ℤ) ≠ 0)) det.symm
  have inj := Matrix.mulVec_injective_of_det_mem_nonZeroDivisors
    (M := Uᵀ) (mem_nonZeroDivisors_of_ne_zero nz)
  have char (y : n → ℤ) : U *ᵥ y = (2:ℤ) • z ↔
      (4:ℤ) • y = (2:ℤ) • (Uᵀ *ᵥ z) := by
    rw [← inj.eq_iff (a := U *ᵥ y) (b := (2:ℤ) • z), mulVec_mulVec,
      frame,smul_mulVec,one_mulVec,mulVec_smul]
  constructor
  · rintro ⟨y,hy⟩ i
    have e := congrFun ((char y).mp hy) i
    simp only [Pi.smul_apply,smul_eq_mul] at e
    exact ⟨y i, by omega⟩
  · intro h
    choose y hy using h
    refine ⟨y,(char y).mpr ?_⟩
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,hy]
    ring

/-- Proposition 12.4. The primary rows of the two forms agree.
Activity is expressed on the primary rows of G U. -/
theorem metricUnique (U G H : Matrix n n ℝ) (hu : IsUnit U.det)
    (d e : n → ℝ) (g : Uᵀ * G * U = diagonal d) (h : Uᵀ * H * U = diagonal e)
    (active : ∀ j, ∃ i, (G*U) i j ≠ 0 ∧ ∀ k, G i k = H i k) :
    G = H := by
  have ut : IsUnit Uᵀ.det := by rwa [det_transpose]
  have a : G * U = Uᵀ⁻¹ * diagonal d := by
    rw [← g, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ ut, Matrix.one_mul]
  have b : H * U = Uᵀ⁻¹ * diagonal e := by
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ ut, Matrix.one_mul]
  have de : d = e := by
    funext j
    obtain ⟨i,ne,row⟩ := active j
    have same : (G*U) i j = (H*U) i j := by simp only [Matrix.mul_apply,row]
    rw [a,b,mul_diagonal,mul_diagonal] at same
    rw [a,mul_diagonal] at ne
    exact mul_left_cancel₀ (left_ne_zero_of_mul ne) same
  have eq : G*U = H*U := by rw [a,b,de]
  have final := congrArg (fun A => A * U⁻¹) eq
  simpa only [Matrix.mul_assoc,mul_nonsing_inv _ hu,Matrix.mul_one] using final
end CodeLattices.Frames
