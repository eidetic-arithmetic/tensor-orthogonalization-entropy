module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Section 2. Work on the support of the projected-basis distribution.
D is the squared index times the squared covolume divided by B^n.
q is the inclusion marginal and r = c/B. -/
namespace CodeLattices.Price
open Finset Real
variable {ι Ω : Type} [Fintype ι] [Fintype Ω] [DecidableEq ι]
  (J : Ω → Finset ι) (P : Ω → ℝ) (q : ι → ℝ)

theorem average (f : ι → ℝ)
    (marginal : ∀ i, (∑ j, if i ∈ J j then P j else 0) = q i) :
    ∑ j, P j * (∑ i ∈ J j, f i) = ∑ i, q i * f i := by
  calc
    _ = ∑ j, ∑ i, (if i ∈ J j then P j else 0) * f i := by
      refine sum_congr rfl fun j _ => ?_
      simp [ite_mul, mul_sum]
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul, marginal]

theorem localPrice (r : ι → ℝ) (D : ℝ) (hD : 0 < D)
    (hp : ∀ j, 0 < P j) (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i)
    (norm : ∑ j, P j = 1)
    (marginal : ∀ i, (∑ j, if i ∈ J j then P j else 0) = q i)
    (minor : ∀ j, ∏ i ∈ J j, r i ≤ D * P j)
    (hadamard : ∀ j, P j ≤ ∏ i ∈ J j, q i) :
    ∑ i, q i * log (r i / q i) ≤ log D := by
  have bound (j : Ω) : ∑ i ∈ J j, log (r i / q i) ≤ log D := by
    rw [← Real.log_prod (fun i _ => (div_pos (hr i) (hq i)).ne'), prod_div_distrib]
    apply Real.log_le_log (div_pos (prod_pos fun i _ => hr i) (prod_pos fun i _ => hq i))
    exact (div_le_iff₀ (prod_pos fun i _ => hq i)).mpr
      ((minor j).trans (mul_le_mul_of_nonneg_left (hadamard j) hD.le))
  rw [← average J P q (fun i => log (r i / q i)) marginal]
  calc
    _ ≤ ∑ j, P j * log D := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (bound j) (hp j).le
    _ = log D := by rw [← sum_mul, norm, one_mul]

theorem entropyIdentity (r : ι → ℝ) (M : Ω → ℝ) (D : ℝ) (hD : 0 < D)
    (hp : ∀ j, 0 < P j) (hr : ∀ i, 0 < r i) (hm : ∀ j, 0 < M j)
    (norm : ∑ j, P j = 1)
    (marginal : ∀ i, (∑ j, if i ∈ J j then P j else 0) = q i)
    (minor : ∀ j, D * P j = M j ^ 2 * ∏ i ∈ J j, r i) :
    log D = (∑ i, q i * log (r i)) - (∑ j, P j * log (P j)) +
      2 * ∑ j, P j * log (M j) := by
  rw [← average J P q (fun i => log (r i)) marginal, mul_sum, ← sum_sub_distrib,
    ← sum_add_distrib]
  calc
    log D = ∑ j, P j * log D := by rw [← sum_mul, norm, one_mul]
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      have h := congrArg log (minor j)
      rw [Real.log_mul hD.ne' (hp j).ne',
          Real.log_mul (pow_ne_zero _ (hm j).ne') (prod_pos fun i _ => hr i).ne',
          Real.log_pow, Real.log_prod (fun i _ => (hr i).ne')] at h
      norm_num at h
      linarith only [congrArg (fun t : ℝ => P j * t) h]

omit [Fintype ι] in
private theorem productOne (r : ι → ℝ) (hr : ∀ i, 1 ≤ r i) (s : Finset ι) : 1 ≤ ∏ i ∈ s, r i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact one_le_mul_of_one_le_of_one_le (hr i) ih

omit [Fintype ι] in
theorem volumeBound (r : ι → ℝ) (D : ℝ)
    (hr : ∀ i, 1 ≤ r i) (norm : ∑ j, P j = 1)
    (minor : ∀ j, ∏ i ∈ J j, r i ≤ D * P j) :
    (Fintype.card Ω : ℝ) ≤ D := by
  calc
    _ = ∑ _j : Ω, (1 : ℝ) := by simp
    _ ≤ ∑ j, D * P j := sum_le_sum fun j _ =>
      (productOne r hr (J j)).trans (minor j)
    _ = D := by rw [← mul_sum, norm, mul_one]

end CodeLattices.Price
