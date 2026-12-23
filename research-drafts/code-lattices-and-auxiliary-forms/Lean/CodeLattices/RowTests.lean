module

public import CodeLattices.Rounding

@[expose] public section
noncomputable section
namespace CodeLattices.RowTests
open Finset Rounding Distribution Geometry
variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Frame ι) (B : ℤ)

def shorts := univ.filter fun i => 0 < q F i ∧ F.c i < B
def longs := univ.filter fun i => (B:ℝ) < F.c i
def loss (j : ι) := ∑ i ∈ shorts F B, F.A j i ^ 2 * (B-F.c i)/F.c i
def energyAt (k : ℤ) (x : ℝ) (v : ℤ) := (k*x - (v:ℝ))^2/x

theorem norm (mn : minimum F B) (i : ι) (hi : i ∈ shorts F B) :
    q F i*F.c i = (B:ℝ)-1 ∧ (B:ℝ)-1 ≤ F.c i ∧ (1-q F i)*F.c i < 1 := by
  obtain ⟨p,l⟩ := (mem_filter.mp hi).2
  have u := mul_le_of_le_one_left (F.pos i).le (rangeQ F i).2
  have e (j : ι) (k : ι) : error F B j 0 (Pi.single i 1) k = -F.A k i := by
    simp [error,Pi.single_apply]
  have m : (B:ℝ)-1 ≤ q F i*F.c i := by
    by_cases g : F.p.Nonempty
    · obtain ⟨j,hj⟩ := g
      rcases mn j hj 0 (Pi.single i 1) with z|z
      · have w := mul_pos p (F.pos i)
        rw [Distribution.length,sum_eq_zero (fun k hk => by
          have t := z k hk
          rw [e,neg_eq_zero] at t
          rw [t]; norm_num)] at w
        exact w.false.elim
      simpa only [e,neg_sq,← Distribution.length] using z
    have w := mul_pos p (F.pos i)
    rw [Distribution.length,not_nonempty_iff_eq_empty.mp g,sum_empty] at w
    exact w.false.elim
  choose Z hz using F.intA
  have z : q F i*F.c i = ((∑ j ∈ F.p, Z j i ^ 2 : ℤ):ℝ) := by
    simp only [Distribution.length,Int.cast_sum,Int.cast_pow,hz]
  have a := u.trans_lt l
  rw [z] at a
  have w : ∑ j ∈ F.p, Z j i ^ 2 < B := by exact_mod_cast a
  have v : ((∑ j ∈ F.p, Z j i ^ 2 : ℤ):ℝ) ≤ B-1 := by
    exact_mod_cast (show ∑ j ∈ F.p, Z j i ^ 2 ≤ B-1 by omega)
  exact ⟨by linarith,m.trans u,by nlinarith⟩

theorem rangeLoss (hb : 4 ≤ B) (mn : minimum F B) (j : ι) (hj : j ∈ F.p) :
    0 ≤ loss F B j ∧ loss F B j ≤ 1-1/((B:ℝ)-1) := by
  have orth (i : ι) (hi : i ∈ shorts F B) (k : ι) (hk : k ∈ shorts F B) :
      dot F i k = if i=k then (B:ℝ)-1 else 0 := by
    split
    · rename_i h; subst k; rw [self,(norm F B mn i hi).1]
    rename_i n
    apply perpendicular F _ _ n
    exact (mul_le_of_le_one_right
      (mul_nonneg (sub_nonneg.mpr (rangeQ F i).2) (F.pos i).le)
      (norm F B mn k hk).2.2.le).trans_lt (norm F B mn i hi).2.2
  have u := cap F B hb mn j hj _ orth
  have b : (4:ℝ) ≤ B := by exact_mod_cast hb
  have w : 0 < (B:ℝ)-1 := by linarith
  constructor
  · exact sum_nonneg fun i hi => div_nonneg (mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (mem_filter.mp hi).2.2.le)) (F.pos i).le
  calc
    _ ≤ (∑ i ∈ shorts F B, F.A j i ^ 2)/((B:ℝ)-1) := by
      rw [sum_div]
      apply sum_le_sum
      intro i hi
      have a := (norm F B mn i hi).2.1
      exact (div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (sq_nonneg _) (by linarith : (B:ℝ)-F.c i ≤ 1))
        (F.pos i).le).trans (div_le_div_of_nonneg_left (sq_nonneg _) w a)
    _ ≤ _ := by field_simp; linarith

theorem missing (j : ι) (hj : j ∈ F.p) (i : ι) (h : i ∉ shorts F B)
    (l : F.c i < B) : F.A j i = 0 := by
  have n : q F i = 0 := by
    by_contra z
    exact h (mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (rangeQ F i).1 (Ne.symm z),l⟩)
  exact Splitting.inactive F _ n _ hj

theorem congruence (j : ι) (hj : j ∈ F.p) : ∃ n : ℤ,
    loss F B j + ∑ i ∈ longs F B, F.A j i ^ 2 * ((B:ℝ)/F.c i) = n := by
  choose Z hz using F.intA
  refine ⟨B - ∑ i, if F.c i ≤ (B:ℝ) then Z j i ^ 2 else 0,?_⟩
  rw [loss,shorts,longs,sum_filter,sum_filter,← sum_add_distrib,Int.cast_sub,Int.cast_sum]
  have a : (B:ℝ) = ∑ i, (B:ℝ)*(F.A j i ^ 2/F.c i) := by rw [← mul_sum,rows F j hj,mul_one]
  conv_rhs => lhs; rw [a]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have pc := F.pos i
  rcases lt_trichotomy (F.c i) (B:ℝ) with l|l|l
  · by_cases p : 0 < q F i
    · simp [l,p,l.not_gt,l.le,hz]; field_simp
    have v := missing F B j hj i (by simp [shorts,p]) l
    have u : Z j i = 0 := by exact_mod_cast (hz j i).symm.trans v
    simp [v,u]
  · simp [← l,hz]; field_simp; ring
  simp [l,l.not_gt,l.not_ge]
  ring

def rounded (j : ι) (k : ℤ) (m : ι → ℤ) (Z : ι → ι → ℤ) (i : ι) :=
    Z j i * (if B < F.c i then m i else k)

theorem test (hb : 4 ≤ B) (mn : minimum F B) (j : ι) (hj : j ∈ F.p)
    (k : ℤ) (m : ι → ℤ) (Z : ι → ι → ℤ) (hz : ∀ i l, F.A i l = (Z i l:ℝ))
    (nz : ¬∀ l ∈ F.p, error F B j k (rounded F B j k m Z) l = 0) :
    1-(1+(k:ℝ)^2*loss F B j)/B ≤
      ∑ i ∈ longs F B, F.A j i ^ 2 * energyAt k (B/F.c i) (m i) := by
  have b : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have t := energy F B mn j hj k _ nz
  suffices (B:ℝ)-1 ≤ (k:ℝ)^2*loss F B j + B*
      ∑ i ∈ longs F B, F.A j i ^ 2 * energyAt k (B/F.c i) (m i) by
    field_simp
    linarith
  apply t.trans
  rw [loss,shorts,longs,sum_filter,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have p := F.pos i
  by_cases l : B < F.c i
  · simp only [l,ite_true,rounded,Int.cast_mul,← hz,energyAt,l.not_gt,and_false,ite_false]
    apply le_of_eq
    field_simp
    ring
  simp only [l,ite_false,rounded,Int.cast_mul,← hz]
  rcases (le_of_not_gt l).eq_or_lt with a|a
  · rw [a]
    simp only [lt_self_iff_false,and_false,ite_false,mul_zero,add_zero]
    field_simp
    ring_nf
    exact le_rfl
  by_cases q : 0 < q F i
  · simp only [q,a,and_self,ite_true,mul_zero,add_zero]
    have r := (norm F B mn i (mem_filter.mpr ⟨mem_univ _,q,a⟩)).2.1
    have s : ((B:ℝ)-F.c i)^2 ≤ B-F.c i := by nlinarith
    calc
      _ = ((k:ℝ)^2 * F.A j i ^ 2 / F.c i) * ((B:ℝ)-F.c i)^2 := by field_simp
      _ ≤ ((k:ℝ)^2 * F.A j i ^ 2 / F.c i) * (B-F.c i) :=
        mul_le_mul_of_nonneg_left s (by positivity)
      _ = _ := by ring
  rw [missing F B j hj i (by simp [shorts,q]) a]
  simp
end CodeLattices.RowTests
