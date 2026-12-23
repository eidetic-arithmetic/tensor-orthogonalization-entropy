module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! Theorem 11.1. The extra row of ones cancels the off-diagonal
correlations. The construction works for every odd finite field. -/
noncomputable section
namespace CodeLattices.Character
open Matrix Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem translate (odd : ringChar F ≠ 2) (a : F) :
    ∑ i, quadraticChar F (i-a) = 0 :=
  ((Equiv.subRight a).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero odd)

theorem correlation (odd : ringChar F ≠ 2) (a b : F) :
    1 + ∑ i, quadraticChar F (i-a) * quadraticChar F (i-b) =
      if a = b then (Fintype.card F : ℤ) else 0 := by
  by_cases eq : a = b
  · subst b
    have e (i : F) : quadraticChar F (i-a) * quadraticChar F (i-a) =
        1 - if i = a then 1 else 0 := by
      by_cases h : i = a
      · simp [h]
      · rw [ite_eq_right h,sub_zero,← sq,quadraticChar_sq_one (sub_ne_zero.mpr h)]
    simp_rw [e,sum_sub_distrib]
    simp
  rw [ite_eq_right eq]
  let inv : Equiv.Perm F := ⟨fun u => u⁻¹,fun u => u⁻¹, inv_inv,inv_inv⟩
  let f := (((Equiv.subRight b).trans inv).trans
    (Equiv.mulLeft₀ (b-a) (sub_ne_zero.mpr (Ne.symm eq)))).trans (Equiv.addLeft 1)
  have e (i : F) : quadraticChar F (f i) =
      (if i = b then 1 else 0) + quadraticChar F (i-a) * quadraticChar F (i-b) := by
    change quadraticChar F (1 + (b-a)*(i-b)⁻¹) = _
    by_cases h : i = b
    · simp [h]
    rw [ite_eq_right h,zero_add]
    have nz := sub_ne_zero.mpr h
    have aux : 1 + (b-a)*(i-b)⁻¹ = (i-a)*(i-b)⁻¹ := by field_simp; ring
    have q : quadraticChar F (i-b)⁻¹ = quadraticChar F (i-b) := by
      calc
        _ = quadraticChar F (i-b)⁻¹ * (quadraticChar F (i-b))^2 := by
          rw [quadraticChar_sq_one nz,mul_one]
        _ = _ := by rw [sq,← mul_assoc,← map_mul,inv_mul_cancel₀ nz,map_one,one_mul]
    rw [aux,map_mul,q]
  have hs := (f.sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero odd)
  simp_rw [e,sum_add_distrib] at hs
  simpa using hs

def frame (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option F) (Option F) ℤ := Matrix.of fun i j =>
  match i,j with
  | none, none => 0
  | some _, none | none, some _ => 1
  | some x, some y => quadraticChar F (x-y)

theorem orthogonal (odd : ringChar F ≠ 2) :
    (frame F)ᵀ * frame F = (Fintype.card F : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_option,Matrix.smul_apply,Matrix.one_apply]
  cases i <;> cases j <;> simp [frame]
  · rename_i a; simpa using translate odd a
  · rename_i a; simpa using translate odd a
  · rename_i a b; simpa [mul_ite] using correlation odd a b

theorem determinant (odd : ringChar F ≠ 2) :
    (frame F).det ^ 2 = (Fintype.card F : ℤ) ^ (Fintype.card F + 1) := by
  have h := congrArg Matrix.det (orthogonal odd)
  rwa [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_smul,
    Matrix.det_one, mul_one, Fintype.card_option] at h
end CodeLattices.Character
