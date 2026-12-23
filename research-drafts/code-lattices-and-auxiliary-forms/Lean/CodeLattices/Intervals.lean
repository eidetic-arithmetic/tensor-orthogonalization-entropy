module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Section 14. Bounds used to rule out interval boxes.
U is small-tail mass, V is missing large-tail mass. -/
namespace CodeLattices.Intervals
open Finset

theorem congruenceWindow {a S U V F M L G lo hi : ℝ} (g : 0 < G) (l : 0 < L)
    (u : 0 ≤ U) (v : 0 ≤ V) (b : F + L*U + 5*V/6 ≤ M)
    (f : F ≤ G*a) (low : lo ≤ S) (high : S ≤ hi)
    {cap : ℝ} (ac : a ≤ cap) :
    lo + F/G - 6*(M-F)/5 ≤ a+S+U-V ∧ a+S+U-V ≤ hi+cap+(M-F)/L := by
  have h₁ : F/G ≤ a := (div_le_iff₀ g).mpr (by linarith)
  have h₂ : U ≤ (M-F)/L := (le_div_iff₀ l).mpr (by linarith)
  constructor
  · linarith [mul_nonneg l.le u]
  · linarith

theorem tailTest {U V L D h : ℝ} (l : 0 < L) (u : 0 ≤ U) (v : 0 ≤ V)
    (budget : L*U + 5*V/6 ≤ D) (need : h ≤ U+V/5) :
    h ≤ D * max (1/L) (6/25) := by
  let m := max (1/L) (6/25)
  have ml : 1 ≤ m*L := (div_le_iff₀ l).mp (le_max_left _ _)
  have mv : 6/25 ≤ m := le_max_right _ _
  have hm : 0 ≤ m := by linarith
  change h ≤ D*m
  linarith [mul_le_mul_of_nonneg_right ml u, mul_le_mul_of_nonneg_right mv v,
    mul_le_mul_of_nonneg_right budget hm]

/-- The original verifier uses c = 0.82. The independent one uses 5/6. -/
theorem tighten {a S U V L D h c lo N : ℝ}
    (l : 0 < L) (gap : L/5 < c) (budget : L*U + c*V ≤ D)
    (need : h ≤ U+V/5) (low : lo ≤ S) (congr : a+S+U-V ≤ N) :
    V ≤ (D-L*h)/(c-L/5) ∧ a ≤ N-lo-h+6/5*((D-L*h)/(c-L/5)) := by
  have bound : V ≤ (D-L*h)/(c-L/5) :=
    (le_div_iff₀ (sub_pos.mpr gap)).mpr (by linarith [mul_le_mul_of_nonneg_left need l.le])
  exact ⟨bound, by linarith⟩

theorem convexEnergy {x y m k t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (k*(t*x+(1-t)*y)-m)^2 / (t*x+(1-t)*y) ≤
      t*((k*x-m)^2/x)+(1-t)*((k*y-m)^2/y) := by
  have h : 0 < t*x+(1-t)*y := by
    rcases ht.eq_or_lt with e|e
    · rw [← e]; simpa using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos e hx) (mul_nonneg (by linarith) hy.le)
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (m*(x-y)))]

theorem highLow {H T : ℝ} (bound : 8*H ≤ T) (nonneg : 0 ≤ T) :
    1.06 * H + 0.991 * (T-H) ≤ T := by linarith

theorem errorToMass {ι : Type} [Fintype ι] (x : ι → ℝ)
    (k : ℝ) (pos : ∀ i, 0 < x i)
    (m : ι → ℝ) (near : ∀ i, (k*x i - m i)^2 ≤ (k*x i)^2) :
    ∑ i, (k*x i - m i)^2 / x i ≤ k^2 * ∑ i, x i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [div_le_iff₀ (pos i)]
  nlinarith only [near i]

end CodeLattices.Intervals
