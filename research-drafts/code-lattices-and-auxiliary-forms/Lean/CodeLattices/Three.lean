module

public import CodeLattices.Nine

@[expose] public section
noncomputable section
namespace CodeLattices.Three
open Finset Real Distribution Rounding RowTests Funding Geometry Index Module High Nine
variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Frame ι)

def certificates := ∀ (high : Prop) [Decidable high] (I : Type) (s : Finset I)
    (x : I → ℝ) (n : I → ℕ) (a : ℝ),
  (∀ i ∈ s, 0 < x i ∧ x i < 1) → 0 ≤ a → a ≤ 7/8 →
  (∃ l : ℤ, a + ∑ i ∈ s, n i*x i = l) →
  (∀ (k : ℤ) (m : I → ℤ), 1 ≤ k → k ≤ 2 → (∀ i ∈ s, x i < 1/4 → m i = 0) →
    1-(1+(k:ℝ)^2*a)/9 ≤ ∑ i ∈ s, n i*energyAt k (x i) (m i)) →
  1.061 * min a (if high then 7/8 else 6/8) <
    ∑ i ∈ s, n i*x i*log (1/x i)*weight (x i) high

def vanishes (Z : ι → ι → ℤ) (j : ι) :=
    ∃ (k : ℤ) (m : ι → ℤ), 1 ≤ k ∧ k ≤ 2 ∧
      (∀ i ∈ longs F 9, 9/F.c i < 1/4 → m i = 0) ∧
      ∀ l ∈ F.p, error F 9 j k (rounded F 9 j k m Z) l = 0

theorem capDebt (mn : minimum F 9) (j : ι) (hj : j ∈ F.p) :
    debt F j ≤ min (loss F 9 j) (if j ∈ rows F (light F) then 7/8 else 6/8) := by
  have g := cap F 9 (by decide) (by simpa using mn) j hj (light F)
    (by norm_num; convert ortho F mn using 1)
  norm_num at g
  apply le_min
  · unfold loss
    norm_num
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro i hi _
    have a := (mem_filter.mp hi).2.2
    norm_num at a
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (F.pos i).le
  apply le_trans (b := (∑ i ∈ light F, F.A j i ^ 2)/8)
  · rw [sum_div]
    apply sum_le_sum
    intro i hi
    have l := (RowTests.norm F 9 (by simpa using mn) i (mem_filter.mp hi).1).2.1
    norm_num at l
    rw [div_le_div_iff₀ (F.pos i) (by norm_num : (0:ℝ) < 8)]
    nlinarith [mul_le_mul_of_nonneg_left l (sq_nonneg (F.A j i))]
  split
  · linarith
  rename_i h
  have a := lt_of_le_of_ne g (fun e => h (mem_filter.mpr ⟨hj,e⟩))
  choose Z hz using F.intA
  have e : ∑ i ∈ light F, F.A j i ^ 2 = (↑(∑ i ∈ light F, Z j i ^ 2 : ℤ):ℝ) := by
    simp [hz]
  rw [e] at a ⊢
  have t : ∑ i ∈ light F, Z j i ^ 2 < 7 := by exact_mod_cast a
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast (show ∑ i ∈ light F, Z j i ^ 2 ≤ 6 by omega)

theorem nonzero (mn : minimum F 9) (cert : certificates)
    (Z : ι → ι → ℤ) (hz : ∀ i j, F.A i j = (Z i j:ℝ))
    (j : ι) (hj : j ∈ F.p) (h : ¬vanishes F Z j) :
    Funding.price 9*debt F j < paid F j := by
  let n (i : ι) := (Z j i).natAbs^2
  have e (i : ι) : (n i:ℝ) = F.A j i ^ 2 := by
    rw [hz]; simp only [n,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs,sq_abs]
  obtain ⟨l,u⟩ := rangeLoss F 9 (by decide) (by simpa using mn) j hj
  norm_num at u
  have w := cert (j ∈ rows F (light F)) ι (longs F 9) (fun i => 9/F.c i) n (loss F 9 j)
    (fun i hi => ⟨div_pos (by norm_num) (F.pos i),(div_lt_one (F.pos i)).mpr
      (by simpa using (mem_filter.mp hi).2)⟩)
    l u (by simp_rw [e]; simpa using congruence F 9 j hj) (by
      intro k m hk g bound
      simp_rw [e]
      simpa using test F 9 (by decide) (by simpa using mn) j hj k m Z hz
        (by simpa using (fun t => h ⟨k,m,hk,g,bound,t⟩ :
          ¬∀ l ∈ F.p, error F 9 j k (rounded F 9 j k m Z) l = 0)))
  have d : 0 ≤ debt F j := by
    apply sum_nonneg
    intro i hi
    have a := (mem_filter.mp (mem_filter.mp hi).1).2.2
    norm_num at a
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (F.pos i).le
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 9)
  rw [← mul_assoc]
  apply lt_of_le_of_lt (mul_le_mul (by linarith [priceNine] : 9*Funding.price 9 ≤ 1.061)
    (capDebt F mn j hj) d (by norm_num))
  apply w.trans_eq
  rw [paid,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [e,one_div,inv_div]
  ring

theorem vanishing (mn : minimum F 9)
    (Z : ι → ι → ℤ) (hz : ∀ i j, F.A i j = (Z i j:ℝ))
    (S : Finset ι) (sub : S ⊆ F.p) (zero : ∀ j ∈ S, vanishes F Z j) :
    ∑ j ∈ S, ∑ i ∈ light F, F.A j i ^ 2/F.c i ≤ (heavy F).card := by
  have mn' : minimum F (↑(9:ℤ)) := by simpa using mn
  have a (i : ι) (hi : i ∈ light F) := (mem_filter.mp hi).1
  have c (i : ι) (hi : i ∈ light F) : F.c i < 9 := by simpa using (mem_filter.mp (a i hi)).2.2
  have d : Disjoint (light F) (heavy F) := disjoint_left.mpr (fun i hi hj =>
    (c i hi).not_ge (mem_filter.mp hj).2.2.1)
  have u (i : ι) (hi : i ∈ light F) (l : ι) (hl : l ∈ shorts F 9) (n : i ≠ l) :
      dot F i l = 0 := by
    apply perpendicular _ _ _ n
    exact (mul_le_of_le_one_right
      (mul_nonneg (sub_nonneg.mpr (rangeQ F i).2) (F.pos i).le)
      (RowTests.norm F 9 mn' l hl).2.2.le).trans_lt
      (RowTests.norm F 9 mn' i (a i hi)).2.2
  apply Vanishing.shared F (light F) S sub 8 (by norm_num) (ortho F mn) _ d
  · intro j hj
    obtain ⟨k,m,lo,_,cut,z⟩ := zero j hj
    refine ⟨k,rounded F 9 j k m Z,by omega,?_,?_,by convert z using 2; norm_num⟩
    · intro i hi
      simp [rounded,(c i hi).not_gt,hz,mul_comm]
    intro i hi l hl
    by_cases g : q F l = 0
    · simp [rounded,← hz,Splitting.inactive F l g j (sub hj)]
    have pl := lt_of_le_of_ne (rangeQ F l).1 (Ne.symm g)
    have n : i ≠ l := by rintro rfl; exact hl (mem_union_left _ hi)
    by_cases v : F.c l < (↑(9:ℤ))
    · rw [u i hi l (mem_filter.mpr ⟨mem_univ _,pl,v⟩) n,zero_mul]
    by_cases w : F.c l ≤ 36
    · by_contra bad
      have t := Vanishing.exception F i l 3 (by norm_num)
        (by norm_num; exact (mem_filter.mp hi).2) n (mul_ne_zero_iff.mp bad).1
      exact hl (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,pl,by simpa using le_of_not_gt v,w,t⟩))
    have r : (↑(9:ℤ):ℝ) < F.c l := by norm_num; linarith
    have l0 := cut l (mem_filter.mpr ⟨mem_univ _,r⟩) (by
      rw [div_lt_iff₀ (F.pos l)]; linarith)
    norm_num at r; simp [rounded,r,l0]

theorem total (mn : minimum F 9) (S : Finset ι) (sub : S ⊆ F.p)
    (charge : ∑ j ∈ S, ∑ i ∈ light F, F.A j i ^ 2/F.c i ≤ (heavy F).card) :
    ∑ j ∈ F.p, loss F 9 j ≤ (charges F).card + ∑ j ∈ F.p \ S, debt F j := by
  have dis : Disjoint (shorts F 9 \ light F) (heavy F) := by
    apply disjoint_left.mpr
    intro i hi h
    have g := (mem_filter.mp (mem_sdiff.mp hi).1).2.2
    norm_num at g
    exact g.not_ge (mem_filter.mp h).2.2.1
  let f (j i : ι) := F.A j i ^ 2*(9-F.c i)/F.c i
  have b (j i : ι) (hi : i ∈ shorts F 9) : f j i ≤ F.A j i ^ 2/F.c i := by
    have l := (RowTests.norm F 9 (by simpa using mn) i hi).2.1
    norm_num at l
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (sq_nonneg _) (by linarith)) (F.pos i).le
  have t (i : ι) (hi : i ∈ shorts F 9 \ light F) : ∑ j ∈ F.p, f j i ≤ 1 := by
    apply le_trans (sum_le_sum (fun j _ => b j i (mem_sdiff.mp hi).1))
    rw [← sum_div,← Distribution.length,mul_div_cancel_right₀ _ (F.pos i).ne']
    exact (rangeQ F i).2
  have g := sum_le_card_nsmul _ _ 1 t
  rw [nsmul_eq_mul,mul_one] at g
  have u : ∑ j ∈ S, debt F j ≤ (heavy F).card :=
    le_trans (sum_le_sum fun j _ => sum_le_sum fun i hi => b j i (mem_filter.mp hi).1) charge
  have e : ∑ j ∈ F.p, loss F 9 j =
      (∑ i ∈ shorts F 9 \ light F, ∑ j ∈ F.p, f j i) + ∑ j ∈ F.p, debt F j := by
    rw [sum_comm (s := shorts F 9 \ light F),← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold loss debt
    norm_num
    exact (sum_sdiff (show light F ⊆ shorts F 9 from filter_subset _ _) (f := f j)).symm
  rw [e,charges,card_union_of_disjoint dis,Nat.cast_add,← sum_sdiff sub (f := debt F)]
  linarith

theorem exclusion (mn : minimum F 9) (av : avoids F) (cert : certificates)
    (cheap : cost F 9 ≤ 1) : shorts F 9 = ∅ := by
  classical
  choose Z hz using F.intA
  let S := F.p.filter (vanishes F Z)
  have sub : S ⊆ F.p := filter_subset _ _
  have k := total F mn S sub (vanishing F mn Z hz S sub (fun _ h => (mem_filter.mp h).2))
  have strict (j : ι) (hj : j ∈ F.p \ S) : Funding.price 9*debt F j < paid F j := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hj
    exact nonzero F mn cert Z hz j a (fun g => b (mem_filter.mpr ⟨a,g⟩))
  have w := priceBound F 9 (by simpa using mn) (by decide)
  rw [Int.cast_ofNat] at w
  have g : 0 < Funding.price 9 := (Distance.logBudget (by norm_num : 4 ≤ (↑(9:ℤ):ℝ))).1
  have r := mul_le_mul_of_nonneg_left k g.le
  rw [mul_add] at r
  have z := log_nonpos (show 0 ≤ cost F 9 by unfold cost; positivity) cheap
  have pay := sum_le_sum (s := F.p \ S) (fun j hj => (strict j hj).le)
  rw [← mul_sum] at pay
  have left : 0 ≤ ∑ j ∈ S, paid F j := by
    apply sum_nonneg
    intro j _
    apply sum_nonneg
    intro i hi
    have h := (mem_filter.mp hi).2
    norm_num at h
    exact mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (F.pos i).le)
      (log_nonneg ((one_le_div (by norm_num : (0:ℝ) < 9)).mpr h.le)))
      (by unfold Nine.weight; split_ifs <;> norm_num)
  have a := balance F mn av
  rw [← sum_sdiff sub] at a
  have nn (i : ι) (_ : i ∈ univ) : 0 ≤ ent F i - extra F i := by
    by_cases h : i ∈ heavy F
    · exact g.le.trans (gapNine F mn i (mem_union_right _ h)).le
    rw [extra,ite_eq_right h,sub_zero,ent]
    have l := (rangeQ F i).1
    have u := (rangeQ F i).2
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (log_nonpos (by linarith) (by linarith))
  have empty : charges F = ∅ := by
    by_contra h
    have t := sum_lt_sum_of_nonempty (nonempty_iff_ne_empty.mpr h) (gapNine F mn)
    rw [sum_const,nsmul_eq_mul] at t
    have v := t.trans_le (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i hi _ => nn i hi))
    rw [sum_sub_distrib] at v
    linarith
  rw [empty,card_empty,Nat.cast_zero,mul_zero] at r
  have s : F.p \ S = ∅ := by
    by_contra h
    have t := sum_lt_sum_of_nonempty (nonempty_iff_ne_empty.mpr h) strict
    rw [← mul_sum] at t
    have v := sum_nonneg nn
    rw [sum_sub_distrib] at v
    linarith
  rw [s,sum_empty,add_zero,empty,card_empty,Nat.cast_zero] at k
  by_contra ne
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
  have hi' := (mem_filter.mp hi).2
  have a := mul_pos hi'.1 (F.pos i)
  rw [Distribution.length] at a
  obtain ⟨j,hj,t⟩ := exists_ne_zero_of_sum_ne_zero a.ne'
  have nn' (j l : ι) (hl : l ∈ shorts F 9) :
      0 ≤ F.A j l ^ 2 * ((↑(9:ℤ):ℝ)-F.c l)/F.c l :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (mem_filter.mp hl).2.2.le)) (F.pos l).le
  have u : 0 < loss F 9 j := sum_pos' (nn' j) ⟨i,hi,div_pos
    (mul_pos (lt_of_le_of_ne (sq_nonneg _) t.symm) (sub_pos.mpr hi'.2)) (F.pos i)⟩
  exact k.not_gt (sum_pos' (fun l _ => sum_nonneg (nn' l)) ⟨j,hj,u⟩)

theorem modulus (cert : certificates)
    (C : AddSubgroup (↥F.p → ZMod 3)) (N : AddSubgroup (ι → ℤ)) (b : Basis ι ℤ N)
    (h : coordinates F N b) (sub : N ≤ ambient F C)
    (mn : Moduli.minimumAt F C 8) :
    Nat.card C ≤ N.relIndex (ambient F C) ∧
    (Nat.card C = N.relIndex (ambient F C) ↔ Moduli.split F 9) := by
  have lo : 2 ≤ (3:ℕ) := by decide
  by_cases ns : ∀ i, 0 < q F i → 9 ≤ F.c i
  · have t := Moduli.noShort F N b C h sub lo (by norm_num; exact ns)
    norm_num at t; exact t
  push Not at ns
  obtain ⟨i,hi,lt⟩ := ns
  have g : (9:ℝ)^F.p.card < F.A.det^2 := by
    by_contra! w
    have u := tests F C N b h sub (by norm_num; exact mn)
    norm_num at u
    have e := exclusion F u (avoid F C N b h sub mn) cert (by
      unfold cost; exact (div_le_one (by positivity)).mpr w)
    have v : i ∈ shorts F 9 := mem_filter.mpr ⟨mem_univ _,hi,by norm_num; exact lt⟩
    rw [e] at v
    exact notMem_empty _ v
  rw [Moduli.unitScale F N b C h sub lo,Moduli.unitEq F N b C h sub lo]
  norm_num
  exact ⟨g.le,fun e => (g.ne e).elim,fun s => (lt.not_ge
    ((s.2 i).resolve_left hi.ne').2.ge).elim⟩

theorem allModuli (small : certificates) (large : Four.certificates)
    {m : ℕ} (hm : 2 ≤ m)
    (C : AddSubgroup (↥F.p → ZMod m)) (N : AddSubgroup (ι → ℤ)) (b : Basis ι ℤ N)
    (h : coordinates F N b) (sub : N ≤ ambient F C)
    (mn : Moduli.minimumAt F C ((m:ℤ)^2-1)) :
    Nat.card C ≤ N.relIndex (ambient F C) ∧
    (Nat.card C = N.relIndex (ambient F C) ↔ Moduli.split F ((m:ℝ)^2)) := by
  rcases (show m=2 ∨ m=3 ∨ 4 ≤ m by omega) with rfl|rfl|le
  · norm_num at mn ⊢
    exact Moduli.binaryOneStep F N b C h sub mn
  · norm_num at mn ⊢
    exact modulus F small C N b h sub mn
  exact Four.allAboveThree F large le C N b h sub mn
end CodeLattices.Three
