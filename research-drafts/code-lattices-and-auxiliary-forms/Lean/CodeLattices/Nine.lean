module

public import CodeLattices.High
public import CodeLattices.Intervals

@[expose] public section
noncomputable section
namespace CodeLattices.Nine
open Finset Real Distribution Geometry Rounding RowTests Funding High

theorem estimate (a r : ℝ) (n : ℕ) (p : 0 < a) (u : 0 < 1+r/n)
    (v : a < (1+r/n)^n) (hn : 0 < n) : log a < r := by
  have t := log_lt_log p v
  rw [log_pow] at t
  have w := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos u) (Nat.cast_nonneg (α := ℝ) n)
  rw [add_sub_cancel_left,mul_div_cancel₀ _ (by positivity)] at w
  exact t.trans_le w

theorem priceNine : price 9 < 0.11788 := by
  unfold Funding.price
  norm_num
  apply estimate _ _ 100 <;> norm_num

theorem fourLog : log 4 < 1.39 := by
  apply estimate _ _ 400 <;> norm_num
  rw [show 400 = 100*4 by decide,pow_mul]
  exact lt_trans (b := (1.4143:ℝ)^4) (by norm_num) (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by decide))

theorem shortGap {z : ℝ} (l : 1/27 ≤ z) (h : z ≤ 1/8) :
    price 9 < -z*log z := by
  apply endpoints (by norm_num) l h
  · have g : log (1/27) < -3.2 := by apply estimate _ _ 60 <;> norm_num
    linarith [priceNine]
  have g : log (1/8) < -1 := by apply estimate _ _ 5 <;> norm_num
  linarith [priceNine]

theorem longGap {z : ℝ} (l : 1/12 ≤ z) (h : z ≤ 7/9) :
    price 9 + 0.06*(1-z)*log 4 < -z*log z := by
  apply endpoints (by norm_num) l h
  · have g : log (1/12) < -2.36 := by apply estimate _ _ 50 <;> norm_num
    nlinarith [priceNine,fourLog,mul_le_mul_of_nonneg_left fourLog.le (show 0 ≤ 1-z by linarith)]
  have g : log (7/9) < -0.25 := by apply estimate _ _ 60 <;> norm_num
  nlinarith [priceNine,fourLog,mul_le_mul_of_nonneg_left fourLog.le (show 0 ≤ 1-z by linarith)]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Frame ι)

def light := (shorts F 9).filter fun i => (1-q F i)*F.c i < 1/3
def heavy := univ.filter fun i => 0 < q F i ∧ (9:ℝ) ≤ F.c i ∧
  F.c i ≤ 36 ∧ 3 < (1-q F i)*F.c i
def charges := (shorts F 9 \ light F) ∪ heavy F
def extra (i : ι) := if i ∈ heavy F then 0.06*q F i*log 4 else 0
def weight (x : ℝ) (high : Prop) [Decidable high] :=
  if 1/4 ≤ x then (if high then (1.06:ℝ) else 0.991) else 1
def paid (j : ι) := ∑ i ∈ longs F 9, F.A j i ^ 2/F.c i * log (F.c i/9) *
  weight (9/F.c i) (j ∈ rows F (light F))
def debt (j : ι) := ∑ i ∈ light F, F.A j i ^ 2 * (9-F.c i)/F.c i

theorem ortho (mn : minimum F 9) (i : ι) (hi : i ∈ light F)
    (j : ι) (hj : j ∈ light F) : dot F i j = if i=j then 8 else 0 := by
  split
  · rename_i e; subst j; rw [self]; convert
      (RowTests.norm F 9 (by simpa using mn) i (mem_filter.mp hi).1).1 using 1; norm_num
  apply perpendicular _ _ _ (by assumption)
  have g := (mem_filter.mp hi).2
  have u := (mem_filter.mp hj).2
  nlinarith [mul_lt_mul_of_pos_right g (by norm_num : (0:ℝ) < 1/3),
    mul_le_mul_of_nonneg_left u.le (mul_nonneg (sub_nonneg.mpr (rangeQ F i).2) (F.pos i).le)]

theorem gapNine (mn : minimum F 9) (i : ι) (hi : i ∈ charges F) :
    Funding.price 9 < ent F i - extra F i := by
  have u := (rangeQ F i).2
  have pc := F.pos i
  unfold ent extra
  rcases mem_union.mp hi with a|a
  · obtain ⟨s,n⟩ := mem_sdiff.mp a
    have w : 1/3 ≤ (1-q F i)*F.c i := le_of_not_gt fun t => n (mem_filter.mpr ⟨s,t⟩)
    have v := (mem_filter.mp s).2.2
    norm_num at v
    rw [ite_eq_right (show i ∉ heavy F from fun g => v.not_ge (mem_filter.mp g).2.2.1),sub_zero]
    have t := (RowTests.norm F 9 (by simpa using mn) i s).1
    norm_num at t
    apply shortGap
    · nlinarith [mul_le_mul_of_nonneg_left v.le (sub_nonneg.mpr u)]
    nlinarith [mul_le_mul_of_nonneg_left v.le (rangeQ F i).1]
  rw [ite_eq_left a,lt_sub_iff_add_lt]
  obtain ⟨t,_,l,h⟩ := (mem_filter.mp a).2
  have g : 8 ≤ q F i*F.c i := by
    have e (j k : ι) : error F 9 j 0 (Pi.single i 1) k = -F.A k i := by
      simp [error,Pi.single_apply]
    have w := mul_pos t pc
    rw [Distribution.length] at w ⊢
    obtain ⟨j,hj⟩ := nonempty_of_sum_ne_zero w.ne'
    rcases mn j hj 0 (Pi.single i 1) with z|z
    · rw [sum_eq_zero (fun k hk => by
        have v := z k hk
        rw [e,neg_eq_zero] at v
        rw [v]; norm_num)] at w
      exact w.false.elim
    norm_num [e] at z
    exact z
  simpa using longGap (z := 1-q F i)
    (by nlinarith [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr u)])
    (by nlinarith [mul_le_mul_of_nonneg_left l t.le])

theorem column (mn : minimum F 9) (av : avoids F) (i : ι) (hi : i ∈ longs F 9) :
    ∑ j ∈ F.p, F.A j i ^ 2 * weight (9/F.c i) (j ∈ rows F (light F)) ≤
    (∑ j ∈ F.p, F.A j i ^ 2) * (if i ∈ heavy F then 1.06 else 1) := by
  have pc := F.pos i
  have p := (mem_filter.mp hi).2
  norm_num at p
  by_cases h : i ∈ heavy F
  · rw [ite_eq_left h,sum_mul]
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold weight; split_ifs <;> norm_num
  rw [ite_eq_right h,mul_one]
  by_cases t : 1/4 ≤ 9/F.c i
  · have l : F.c i ≤ 36 := by rw [le_div_iff₀ pc] at t; linarith
    have perp (k : ι) (hk : k ∈ light F) : dot F k i = 0 := by
      have a := (mem_filter.mp (mem_filter.mp hk).1).2.2
      norm_num at a
      by_contra ne
      have e := Vanishing.exception F k i 3 (by norm_num)
        (by norm_num; exact (mem_filter.mp hk).2) (by rintro rfl; linarith) ne
      have r : 0 < q F i := by
        by_contra! z
        have g := le_antisymm z (rangeQ F i).1
        exact ne (sum_eq_zero fun j hj => by rw [Splitting.inactive F i g j hj,mul_zero])
      exact h (mem_filter.mpr ⟨mem_univ _,r,p.le,l,e⟩)
    have sub : rows F (light F) ⊆ F.p := filter_subset _ _
    have g := Intervals.highLow (bessel F _ (ortho F mn) av i perp)
      (sum_nonneg fun _ _ => sq_nonneg _)
    rw [← sum_sdiff sub]
    have w : ∑ j ∈ F.p \ rows F (light F),
        F.A j i ^ 2 * weight (9/F.c i) (j ∈ rows F (light F)) =
        0.991 * ∑ j ∈ F.p \ rows F (light F), F.A j i ^ 2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      simp only [weight,ite_eq_left t,ite_eq_right (mem_sdiff.mp hj).2,mul_comm]
    rw [w, sum_congr (s₁ := rows F (light F)) (f := fun j => F.A j i ^ 2 *
      weight (9/F.c i) (j ∈ rows F (light F))) (g := fun j => 1.06*F.A j i ^ 2)
      rfl (fun j hj => by simp only [weight,ite_eq_left t,ite_eq_left hj,mul_comm]),← mul_sum]
    linarith [sum_sdiff sub (f := fun j => F.A j i ^ 2)]
  simp only [weight,ite_eq_right t,mul_one,le_refl]

theorem balance (mn : minimum F 9) (av : avoids F) :
    ∑ j ∈ F.p, paid F j ≤ (∑ j ∈ F.p, income F 9 j) + ∑ i, extra F i := by
  unfold paid income
  rw [sum_comm,sum_comm (s := F.p)]
  have t : ∑ i ∈ longs F 9, extra F i ≤ ∑ i, extra F i := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro i _ _
    unfold extra
    split
    · exact mul_nonneg (mul_nonneg (by norm_num) (rangeQ F i).1) (log_nonneg (by norm_num))
    exact le_rfl
  apply le_trans _ (add_le_add_right t _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have pc := F.pos i
  have p := (mem_filter.mp hi).2
  norm_num at p
  have g := mul_le_mul_of_nonneg_right (column F mn av i hi)
    (div_nonneg (log_nonneg ((one_le_div (by norm_num : (0:ℝ) < 9)).mpr p.le)) pc.le)
  rw [sum_mul,← Distribution.length] at g
  have e : ∑ j ∈ F.p, F.A j i ^ 2/F.c i*log (F.c i/(↑(9:ℤ))) = q F i*log (F.c i/9) := by
    rw [← sum_mul,← sum_div,← Distribution.length,mul_div_cancel_right₀ _ pc.ne']
    norm_num
  rw [e]
  apply le_trans _ (le_trans g _)
  · apply sum_le_sum
    intro j _
    exact le_of_eq (by ring)
  unfold extra
  by_cases h : i ∈ heavy F
  · rw [ite_eq_left h,ite_eq_left h]
    have l := (mem_filter.mp h).2.2.2.1
    have u := Real.log_le_log (by positivity : 0 < F.c i/9) (by linarith : F.c i/9 ≤ 4)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left u (rangeQ F i).1]
  rw [ite_eq_right h,ite_eq_right h]
  field_simp
  ring_nf
  exact le_rfl
end CodeLattices.Nine
