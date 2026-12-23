module

public import CodeLattices.OneStep
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
noncomputable section
namespace CodeLattices.Four
open Real Finset Distribution RowTests OneStep Funding Index Module

def Cases (B cap budget : ℝ) := ∀ (I : Type) (s : Finset I) (x : I → ℝ)
    (n : I → ℕ) (a : ℝ),
  (∀ i ∈ s, 0 < x i ∧ x i < 1) → 0 ≤ a → a ≤ cap →
  (∃ l : ℤ, a + ∑ i ∈ s, n i*x i = l) →
  (∀ (k : ℤ) (m : I → ℤ), 1 ≤ k → k ≤ 6 → (∀ i ∈ s, x i < 1/12 → m i = 0) →
    1-(1+(k:ℝ)^2*a)/B ≤ ∑ i ∈ s, n i*energyAt k (x i) (m i)) →
  min budget ((1+1/(2*(B-1)))*a) < ∑ i ∈ s, n i*x i*log (1/x i)

def small (B : ℝ) := Cases B (1-1/(B-1)) 1
def certificates := small 16 ∧ small 25 ∧ small 36 ∧ Cases 49 1 1

theorem trapezoid (B : ℤ) (h : 4 ≤ B) :
    B*price B ≤ 1+1/(2*((B:ℝ)-1)) := by
  have g : (4:ℝ) ≤ B := by exact_mod_cast h
  have b : 0 < (B:ℝ) := by linarith
  have w : 0 < (B:ℝ)-1 := by linarith
  have t := self_le_sinh_iff.mpr (Distance.logBudget g).1.le
  rw [sinh_eq,exp_neg,exp_log (div_pos b w),inv_div] at t
  apply le_trans (mul_le_mul_of_nonneg_left t b.le)
  apply le_of_eq
  field_simp
  ring

theorem reduce (B : ℤ) (h : 4 ≤ B) (b cap : ℝ)
    (lo : 4 ≤ b) (le : b ≤ B) (u : 1-1/((B:ℝ)-1) ≤ cap)
    (c : Cases b cap 1) : Scalar B := by
  intro I s x n a hx pa ha cong tests
  have w : 0 < (B:ℝ)-1 := by linarith
  have pb : 0 < b := by linarith
  have v := c I s x n a hx pa (ha.trans u) cong (by
    intro k m l k6 cut
    exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) pb le) _)
      (tests k m l k6 cut))
  apply lt_of_le_of_lt _ v
  apply le_min
  · have e := (Distance.logBudget (show 4 ≤ (B:ℝ) by linarith)).2
    have g := mul_le_mul_of_nonneg_left e.le (show 0 ≤ (B:ℝ) by linarith)
    apply (mul_le_mul_of_nonneg_right g pa).trans
    apply (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (B:ℝ)*(1/(B-1)))).trans
    field_simp
    nlinarith
  apply mul_le_mul_of_nonneg_right _ pa
  exact (trapezoid B h).trans (add_le_add_right
    (one_div_le_one_div_of_le (by linarith) (by linarith)) _)

theorem squares (m : ℕ) (hm : 4 ≤ m) (c : certificates) : Scalar ((m:ℤ)^2) := by
  have h : 4 ≤ (m:ℤ)^2 := by exact_mod_cast (show 4 ≤ m^2 by nlinarith)
  rcases c with ⟨a,b,d,e⟩
  rcases (show m=4 ∨ m=5 ∨ m=6 ∨ 7 ≤ m by omega) with rfl|rfl|rfl|l
  · exact reduce _ h 16 _ (by norm_num) (by norm_num) (by norm_num) a
  · exact reduce _ h 25 _ (by norm_num) (by norm_num) (by norm_num) b
  · exact reduce _ h 36 _ (by norm_num) (by norm_num) (by norm_num) d
  have g : (49:ℝ) ≤ ↑((m:ℤ)^2) := by exact_mod_cast (show 49 ≤ m^2 by nlinarith)
  exact reduce _ h 49 1 (by norm_num) g (sub_le_self _ (by
    exact one_div_nonneg.mpr (by linarith))) e

theorem allAboveThree {ι : Type} [Fintype ι] [DecidableEq ι] (F : Frame ι)
    (c : certificates) {m : ℕ} (hm : 4 ≤ m)
    (C : AddSubgroup (↥F.p → ZMod m)) (N : AddSubgroup (ι → ℤ)) (b : Basis ι ℤ N)
    (h : coordinates F N b) (sub : N ≤ ambient F C)
    (mn : Moduli.minimumAt F C ((m:ℤ)^2-1)) :
    Nat.card C ≤ N.relIndex (ambient F C) ∧
    (Nat.card C = N.relIndex (ambient F C) ↔ Moduli.split F ((m:ℝ)^2)) :=
  modulus F hm (squares m hm c) C N b h sub mn
end CodeLattices.Four
