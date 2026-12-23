module

public import CodeLattices.Geometry

@[expose] public section
noncomputable section
namespace CodeLattices.Matching
open Matrix Finset Distribution Geometry Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Frame ι) (P S : Finset ι)

def inside (i : ι) := ∀ k ∈ F.p, k ∉ P → F.A k i = 0

theorem restrictDot (sub : P ⊆ F.p) (i j : ι) (h : inside F P i) :
    ∑ k ∈ P, F.A k i*F.A k j = dot F i j :=
  sum_subset sub fun k hk hn => by rw [h k hk hn,zero_mul]

theorem capacityAt (sub : P ⊆ F.p)
    (loc : ∀ i ∈ S, inside F P i)
    (len : ∀ i ∈ S, q F i*F.c i = 2)
    (small : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (F.c i-2)*(F.c j-2)<1) :
    S.card ≤ 2*(P.card/2) := by
  let A := F.A.submatrix (fun i : ↥P => i.val) (fun i : ↥S => i.val)
  suffices Aᵀ * A = (2:ℝ) • (1 : Matrix ↥S ↥S ℝ) by
    simpa using capacity A (fun i j => F.intA i j) this
  ext i j
  rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply]
  simp only [A,transpose_apply,submatrix_apply,smul_eq_mul]
  rw [← sum_subtype P (fun _ => Iff.rfl) (fun k => F.A k i * F.A k j),
    restrictDot F P sub _ _ (loc i i.property)]
  by_cases e : i=j
  · subst j; simp [self,len i i.property]
  have n := Subtype.val_injective.ne e
  rw [ite_eq_right e,mul_zero,perpendicular F _ _ n]
  rw [sub_mul 1 (q F i),sub_mul 1 (q F j),one_mul,one_mul,len i i.property,len j j.property]
  exact small i i.property j j.property n

theorem massAt (sub : P ⊆ F.p) (loc : ∀ i ∈ S, inside F P i) :
    ∑ i ∈ S, q F i ≤ P.card := by
  have e (i : ι) (hi : i ∈ S) : q F i = ∑ k ∈ P, F.A k i ^ 2/F.c i := by
    rw [← sum_div]
    simp only [sq]
    rw [restrictDot F P sub i i (loc i hi),self,mul_div_cancel_right₀ _ (F.pos i).ne']
  rw [sum_congr rfl e,sum_comm]
  have h := sum_le_sum (s := P) (fun k hk =>
    (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (f := fun i => F.A k i ^ 2/F.c i)
      (fun i _ _ => div_nonneg (sq_nonneg _) (F.pos i).le)).trans_eq (rows F k (sub hk)))
  simpa using h

theorem classBound (sub : P ⊆ F.p)
    (loc : ∀ i ∈ S, q F i*F.c i = 2 → inside F P i) :
    ∑ i ∈ S, middle (q F i) (F.c i) ≤
      2*(2*((P.card/2:ℕ):ℝ)-∑ i ∈ S, good (q F i) (F.c i)) := by
  let G := S.filter fun i => q F i*F.c i = 2 ∧ F.c i < 11/4
  let T := S.filter fun i => q F i*F.c i = 2 ∧ 11/4 ≤ F.c i ∧ F.c i < 10/3
  change (∑ i ∈ S, if q F i*F.c i = 2 ∧ 11/4 ≤ F.c i ∧ F.c i < 10/3 then q F i else 0)
    ≤ 2*(2*((P.card/2:ℕ):ℝ)-∑ i ∈ S, if q F i*F.c i = 2 ∧ F.c i < 11/4 then q F i else 0)
  rw [← sum_filter,← sum_filter]
  change ∑ i ∈ T, q F i ≤ 2*(2*((P.card/2:ℕ):ℝ)-∑ i ∈ G, q F i)
  have gs (i : ι) (hi : i ∈ G) := (mem_filter.mp hi).2
  have ts (i : ι) (hi : i ∈ T) := (mem_filter.mp hi).2
  have a (i : ι) (hi : i ∈ G) : inside F P i := loc i (mem_filter.mp hi).1 (gs i hi).1
  have b (i : ι) (hi : i ∈ T) : inside F P i := loc i (mem_filter.mp hi).1 (ts i hi).1
  have nn (i : ι) (h : q F i*F.c i = 2) : 2 ≤ F.c i := by
    nlinarith [(rangeQ F i).2,F.pos i]
  have small (i : ι) (hi : i ∈ G) (j : ι) (hj : j ∈ G ∪ T) :
      (F.c i-2)*(F.c j-2)<1 := by
    have l : F.c j < 10/3 := by
      rcases mem_union.mp hj with h|h
      · linarith [(gs j h).2]
      exact (ts j h).2.2
    nlinarith [(gs i hi).2,nn i (gs i hi).1]
  have u := sum_le_card_nsmul G (q F) 1 (fun i _ => (rangeQ F i).2)
  rw [nsmul_eq_mul,mul_one] at u
  by_cases t : T = ∅
  · have w := capacityAt F P G sub a (fun i hi => (gs i hi).1)
      (fun i hi j hj _ => small i hi j (mem_union_left _ hj))
    have v : (G.card:ℝ) ≤ 2*((P.card/2:ℕ):ℝ) := by exact_mod_cast w
    rw [t,sum_empty]; linarith
  obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr t
  have dis : Disjoint G T := disjoint_left.mpr (fun i hi ht =>
    (gs i hi).2.not_ge (ts i ht).2.1)
  have w := capacityAt F P (insert k G) sub (by
    intro i hi; rcases mem_insert.mp hi with rfl|h
    · exact b i hk
    exact a i h) (by
    intro i hi; rcases mem_insert.mp hi with rfl|h
    · exact (ts i hk).1
    exact (gs i h).1) (by
    intro i hi j hj ne
    rcases mem_insert.mp hi with rfl|h
    · rw [mul_comm]
      exact small j ((mem_insert.mp hj).resolve_left ne.symm) i (mem_union_right _ hk)
    apply small i h
    rcases mem_insert.mp hj with rfl|g
    · exact mem_union_right _ hk
    exact mem_union_left _ g)
  rw [card_insert_of_notMem (fun h => disjoint_left.mp dis h hk)] at w
  have m := massAt F P (G ∪ T) sub (by
    intro i hi; exact (mem_union.mp hi).elim (a i) (b i))
  rw [sum_union dis] at m
  have v : (P.card:ℝ) + G.card ≤ 4*((P.card/2:ℕ):ℝ) := by
    exact_mod_cast (show P.card+G.card ≤ 4*(P.card/2) by omega)
  linarith

variable {α : Type} [Fintype α] [DecidableEq α]

def pairs (label : ι → α) :=
  ∑ a, (F.p.filter fun k => label k = a).card / 2

theorem matching (label col : ι → α)
    (loc : ∀ i, q F i*F.c i = 2 → ∀ k ∈ F.p, F.A k i ≠ 0 → label k = col i) :
    ∑ i, middle (q F i) (F.c i) ≤
      2*(2*(pairs F label:ℝ)-∑ i, good (q F i) (F.c i)) := by
  have e (a : α) := classBound F (F.p.filter fun k => label k = a)
    (univ.filter fun i => col i = a) (filter_subset _ _) (by
      intro i hi w k hk h
      by_contra n
      exact h (mem_filter.mpr ⟨hk,(loc i w k hk n).trans (mem_filter.mp hi).2⟩))
  have t := sum_le_sum (s := univ) fun a _ => e a
  rw [sum_fiberwise,← mul_sum,sum_sub_distrib,sum_fiberwise,← mul_sum] at t
  simpa only [pairs,Nat.cast_sum] using t
end CodeLattices.Matching
