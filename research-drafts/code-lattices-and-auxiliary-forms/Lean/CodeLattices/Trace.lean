module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Lemma 9.1 and the weighted trace step of Theorem 13.1.
Take x i j = sqrt(lambda j) times eigenvector j evaluated at test i.
In fact the bound holds for every integral Gram factor, without orthogonal columns. -/
namespace CodeLattices.Trace
open Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → κ → ℝ)

noncomputable def gram (i k : ι) := ∑ j, x i j * x k j

omit [Fintype ι] in
theorem identityBlock (M : ι → ι → ℤ) (fac : ∀ i k, (M i k : ℝ) = gram x i k)
    (sep : ∀ i k, i ≠ k → x i ≠ x k ∧ x i ≠ -x k)
    (i k : ι) (hi : M i i = 1) (hk : M k k = 1) (ne : i ≠ k) :
    gram x i k = 0 := by
  obtain ⟨u,hu⟩ := Function.ne_iff.mp (sep i k ne).1
  obtain ⟨v,hv⟩ := Function.ne_iff.mp (sep i k ne).2
  have sub : 0 < ∑ j, (x i j - x k j)^2 := lt_of_lt_of_le
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hu)) (single_le_sum
      (f := fun j => (x i j - x k j)^2) (fun j _ => sq_nonneg _) (mem_univ u))
  have add : 0 < ∑ j, (x i j + x k j)^2 := lt_of_lt_of_le
    (sq_pos_of_ne_zero (mt eq_neg_of_add_eq_zero_left hv)) (single_le_sum
      (f := fun j => (x i j + x k j)^2) (fun j _ => sq_nonneg _) (mem_univ v))
  simp_rw [sub_sq, pow_two, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum] at sub
  simp_rw [add_sq, pow_two, mul_assoc, sum_add_distrib, ← mul_sum] at add
  unfold gram at fac
  rw [← fac, ← fac, ← fac, hi,hk] at sub add
  simp only [Int.cast_one] at sub add
  have a : (-1 : ℝ) < M i k := by linarith
  have b : (M i k : ℝ) < 1 := by linarith
  norm_cast at a b
  have z : M i k = 0 := by omega
  unfold gram
  rw [← fac,z,Int.cast_zero]

omit [Fintype ι] in
theorem bessel (s : Finset ι) (orth : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → gram x i k = 0)
    (unit : ∀ i ∈ s, gram x i i = 1) (j : κ) :
    ∑ i ∈ s, x i j ^ 2 ≤ 1 := by
  classical
  let y (l : κ) := ∑ i ∈ s, x i j * x i l
  have hy (i : ι) (hi : i ∈ s) : ∑ l, y l * x i l = x i j := by
    simp only [y,sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum]
    change ∑ k ∈ s, x k j * gram x k i = _
    rw [sum_eq_single_of_mem i hi (fun k hk ne => by rw [orth k hk i hi ne,mul_zero]),
      unit i hi,mul_one]
  have eq : ∑ l, y l ^ 2 = y j := by
    calc
      _ = ∑ l, ∑ i ∈ s, x i j * (y l * x i l) := by
        refine sum_congr rfl fun l _ => ?_
        rw [sq]
        conv => lhs; rhs; unfold y
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ = y j := by
        rw [sum_comm]
        exact sum_congr rfl fun i hi => by rw [← mul_sum,hy i hi]
  have le : y j ^ 2 ≤ ∑ l, y l ^ 2 := single_le_sum (fun l _ => sq_nonneg (y l)) (mem_univ j)
  rw [eq] at le
  simp_rw [sq]
  change y j ≤ 1
  nlinarith

theorem weighted (M : ι → ι → ℤ) (fac : ∀ i k, (M i k : ℝ) = gram x i k)
    (nz : ∀ i, x i ≠ 0) (sep : ∀ i k, i ≠ k → x i ≠ x k ∧ x i ≠ -x k)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ 1) :
    2 * ∑ i, w i ≤ (∑ i, w i * M i i) + ∑ j, min 1 (∑ i, w i * x i j ^ 2) := by
  classical
  let s := univ.filter fun i => M i i = 1
  have mem (i : ι) : i ∈ s ↔ M i i = 1 := by simp [s]
  have unit (i : ι) (hi : i ∈ s) : gram x i i = 1 := by
    rw [← fac,(mem i).mp hi,Int.cast_one]
  have orth := fun i hi k hk => identityBlock x M fac sep i k ((mem i).mp hi) ((mem k).mp hk)
  have cost (j : κ) : ∑ i ∈ s, w i * x i j ^ 2 ≤ min 1 (∑ i, w i * x i j ^ 2) := by
    apply le_min
    · exact le_trans (sum_le_sum (fun i _ => mul_le_of_le_one_left (sq_nonneg _) (hu i)))
        (bessel x s orth unit j)
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        mul_nonneg (hw i) (sq_nonneg _)
  have pay : ∑ i ∈ s, w i ≤ ∑ j, min 1 (∑ i, w i * x i j ^ 2) := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun j _ => cost j)
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    simp_rw [← mul_sum,sq]
    change _ = w i * gram x i i
    rw [unit i hi,mul_one]
  apply le_trans _ (add_le_add_right pay _)
  rw [show s = univ.filter (fun i => M i i = 1) from rfl,
    sum_filter, ← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  split
  · rename_i h
    rw [h,Int.cast_one]; linarith
  · rename_i h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (nz i)
    have pos : 0 < (M i i : ℝ) := by
      rw [fac,gram]
      simp_rw [← sq]
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hj)
        (single_le_sum (fun l _ => sq_nonneg (x i l)) (mem_univ j))
    norm_cast at pos
    have hi : (2 : ℝ) ≤ M i i := by exact_mod_cast (show 2 ≤ M i i by omega)
    nlinarith [hw i]

theorem integralTrace (M : ι → ι → ℤ) (fac : ∀ i k, (M i k : ℝ) = gram x i k)
    (nz : ∀ i, x i ≠ 0) (sep : ∀ i k, i ≠ k → x i ≠ x k ∧ x i ≠ -x k) :
    2 * (Fintype.card ι : ℝ) ≤ (∑ i, (M i i : ℝ)) + ∑ j, min 1 (∑ i, x i j ^ 2) := by
  simpa using weighted x M fac nz sep (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
end CodeLattices.Trace
