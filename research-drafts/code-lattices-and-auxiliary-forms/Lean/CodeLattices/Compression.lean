module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Sections 12 and 14. The rows of U are orthonormal. Tests with
different multipliers share a single exceptional column space. -/
namespace CodeLattices.Compression
open Finset Matrix
variable {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]

theorem contraction [DecidableEq ι] (U : ι → κ → ℝ)
    (ortho : ∀ i j, ∑ l, U i l * U j l = if i = j then 1 else 0)
    (z : κ → ℝ) : ∑ i, (∑ l, U i l * z l)^2 ≤ ∑ l, z l ^ 2 := by
  let v (i : ι) := ∑ l, U i l * z l
  let w (l : κ) := ∑ i, v i * U i l
  have expand (y : κ → ℝ) : ∑ l, w l * y l = ∑ i, v i * (∑ l, U i l * y l) := by
    simp only [w, sum_mul, mul_assoc, mul_sum]
    rw [sum_comm]
  have left (i : ι) : ∑ l, U i l * w l = v i := by
    calc
      _ = ∑ j, v j * (∑ l, U i l * U j l) := by
        simp only [w,mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => mul_left_comm _ _ _
      _ = _ := by simp [ortho]
  have h : 0 ≤ ∑ l, (z l - w l)^2 := sum_nonneg fun _ _ => sq_nonneg _
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum] at h
  have e₁ : ∑ l, z l * w l = ∑ i, (v i)^2 := by
    simp_rw [mul_comm (z _) (w _),expand,sq]
    rfl
  have e₂ : ∑ l, w l ^ 2 = ∑ i, (v i)^2 := by
    simp_rw [sq,expand,left]
  rw [e₁,e₂] at h
  change ∑ i, (v i)^2 ≤ _
  linarith

theorem errorEnergy [DecidableEq ι] (U : ι → κ → ℝ)
    (ortho : ∀ i j, ∑ l, U i l * U j l = if i = j then 1 else 0)
    (e : κ → ℝ) :
    ∑ j, ∑ i, (∑ l, U i l * (e l * U j l))^2 ≤
      ∑ l, (∑ j, U j l ^ 2) * e l ^ 2 := by
  refine le_trans (sum_le_sum fun j _ => contraction U ortho (fun l => e l * U j l)) ?_
  rw [sum_comm]
  simp_rw [mul_pow,← mul_sum,mul_comm (e _ ^ 2)]
  exact le_rfl

omit [Fintype ι] in
/-- Each column may choose its own vanishing test k. The rank charge
is the number of exceptional columns, independent of the number of tests. -/
theorem sharedRank (A : Matrix ι κ ℝ) (B : Matrix ι η ℝ)
    (vanish : ∀ j, ∃ (k : ℝ) (v : η → ℝ), k ≠ 0 ∧
      ∀ i, k * A i j = ∑ l, B i l * v l) :
    A.rank ≤ Fintype.card η := by
  choose k v hk hv using vanish
  let C : Matrix η κ ℝ := Matrix.of fun l j => v j l / k j
  have eq : A = B * C := by
    ext i j
    simp only [Matrix.mul_apply, C, of_apply, div_eq_mul_inv, ← mul_assoc, ← sum_mul, ← hv]
    have := hk j
    field_simp
  rw [eq]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

/-- The short contribution to the error is bounded by k^2 times its deficit. -/
theorem shortError (x d : κ → ℝ) (k : ℝ) (hx : ∀ i, 0 ≤ x i)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    ∑ i, x i * (k*d i)^2 ≤ k^2 * ∑ i, x i*d i := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (hd i).1 (hd i).2) (hx i)) (sq_nonneg k)
  nlinarith only [h]
end CodeLattices.Compression
