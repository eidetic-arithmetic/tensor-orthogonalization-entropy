module

public import Mathlib.GroupTheory.Index
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! Section 11. A centred cube argument for arbitrary retained columns.
H is the subgroup of integer pairings. The reconstruction hypothesis
is only used for differences supported in the retained coordinates. -/
namespace CodeLattices.Cube
open Finset
variable {ι κ : Type} [Fintype ι]

theorem coordinate (d v : ι → ℤ) (c : ι → ℝ) (pc : ∀ i, 0 < c i)
    (small : ∀ i, |d i| ≤ 1) (mass : ∑ i, (v i : ℝ)^2 / c i < 1)
    (y : ℤ) (expand : (y : ℝ) = ∑ i, (d i : ℝ) * (v i : ℝ) / c i) : y = 0 := by
  have bound (i : ι) : |(d i : ℝ) * (v i : ℝ) / c i| ≤ (v i : ℝ)^2 / c i := by
    rw [abs_div, abs_mul, abs_of_pos (pc i)]
    apply div_le_div_of_nonneg_right _ (pc i).le
    have h : |(d i : ℝ)| ≤ 1 := by exact_mod_cast small i
    by_cases zero : v i = 0
    · simp [zero]
    have l : 1 ≤ |(v i : ℝ)| := by exact_mod_cast Int.one_le_abs zero
    rw [← sq_abs]
    nlinarith [abs_nonneg (v i : ℝ)]
  by_contra ne
  have low : 1 ≤ |(y:ℝ)| := by exact_mod_cast Int.one_le_abs ne
  rw [expand] at low
  exact (not_lt.mpr (low.trans ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => bound i)))) mass

def bit (x : Bool) : ℤ := if x then 1 else 0

theorem cubeIndex {J : Type}
    (H : AddSubgroup (J → ℤ)) [Finite ((J → ℤ) ⧸ H)]
    (embed : (ι → ℤ) →+ (J → ℤ)) (inj : Function.Injective embed)
    (v : κ → ι → ℤ) (c : ι → ℝ) (pc : ∀ i, 0 < c i)
    (mass : ∀ j, ∑ i, (v j i : ℝ)^2 / c i < 1)
    (reconstruct : ∀ d, embed d ∈ H → ∃ y : κ → ℤ,
      (∀ j, (y j : ℝ) = ∑ i, (d i : ℝ) * (v j i : ℝ) / c i) ∧
      (y = 0 → embed d = 0)) :
    2 ^ Fintype.card ι ≤ H.index := by
  classical
  let code (x : ι → Bool) := fun i => bit (x i)
  let f (x : ι → Bool) : (J → ℤ) ⧸ H := QuotientAddGroup.mk (embed (code x))
  have one : Function.Injective f := by
    intro a b eq
    have h : embed (code a) - embed (code b) ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp eq
    rw [← map_sub] at h
    obtain ⟨y,hy,z⟩ := reconstruct _ h
    have small (i : ι) : |(code a - code b) i| ≤ 1 := by
      simp only [Pi.sub_apply,code]
      cases a i <;> cases b i <;> decide
    have yz : y = 0 := funext fun j => coordinate _ _ c pc small (mass j) (y j) (hy j)
    have e := sub_eq_zero.mp (inj ((z yz).trans (map_zero embed).symm))
    funext i
    have ei := congrFun e i
    simp only [code] at ei
    cases ha : a i <;> cases hb : b i <;> simp_all only [bit, Bool.false_eq_true,
      ite_false,ite_true,zero_ne_one,one_ne_zero]
  have h := Nat.card_le_card_of_injective f one
  rw [Nat.card_eq_fintype_card (α := ι → Bool),Fintype.card_fun,Fintype.card_bool] at h
  exact h
end CodeLattices.Cube
