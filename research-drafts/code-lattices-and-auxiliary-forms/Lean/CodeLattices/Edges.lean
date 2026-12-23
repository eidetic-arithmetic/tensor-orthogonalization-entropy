module

public import CodeLattices.Classification

@[expose] public section
noncomputable section
namespace CodeLattices.Edges
open Finset Distribution Geometry Binary Radical Triples Matching Classification
variable {ι α : Type} [Fintype ι] [DecidableEq ι] (F : Frame ι)

def occupied := (edges F).image (supp F)
def fiber (s : Finset ι) := (edges F).filter fun i => supp F i = s

theorem info {i : ι} (hi : i ∈ edges F) :
    q F i = 1 ∧ F.c i = 2 ∧ q F i*F.c i = 2 ∧ (supp F i).card = 2 := by
  obtain ⟨a,b⟩ := (mem_filter.mp hi).2
  have e : q F i*F.c i = 2 := by rw [a,b,one_mul]
  have t := cardinal F i (by linarith)
  rw [e] at t
  exact ⟨a,b,e,by exact_mod_cast t⟩

theorem two {s : Finset ι} (hs : s ∈ occupied F) : s.card = 2 ∧ s ⊆ F.p := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
  exact ⟨(info F hi).2.2.2,filter_subset _ _⟩

theorem separate : (↑(occupied F) : Set (Finset ι)).PairwiseDisjoint id := by
  intro s hs t ht ne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  have d := perpendicular F i j (fun e => ne (by rw [e]))
    (by rw [(info F hi).1]; norm_num)
  apply disjoint_left.mpr
  intro a ha hb
  change a ∈ supp F i at ha
  change a ∈ supp F j at hb
  have c : (supp F i ∩ supp F j).card = 1 := by
    have l := card_pos.mpr (show (supp F i ∩ supp F j).Nonempty from
      ⟨a,mem_inter.mpr ⟨ha,hb⟩⟩)
    by_contra w
    have u : 2 ≤ (supp F i ∩ supp F j).card := by omega
    exact ne ((eq_of_subset_of_card_le inter_subset_left
      ((info F hi).2.2.2.le.trans u)).symm.trans (eq_of_subset_of_card_le inter_subset_right
      ((info F hj).2.2.2.le.trans u)))
  have e : supp F i ∩ supp F j = {a} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha,hb⟩))
      (by rw [card_singleton,c])).symm
  unfold dot at d
  rw [sum_eq_single_of_mem a (mem_filter.mp ha).1] at d
  · exact (mul_ne_zero (mem_filter.mp ha).2 (mem_filter.mp hb).2) d
  intro b b1 b2
  by_contra h
  have g := mul_ne_zero_iff.mp h
  have t : b ∈ supp F i ∩ supp F j := mem_inter.mpr
    ⟨mem_filter.mpr ⟨b1,g.1⟩,mem_filter.mpr ⟨b1,g.2⟩⟩
  exact b2 (mem_singleton.mp (e ▸ t))

theorem atMost {s : Finset ι} (hs : s ∈ occupied F) : (fiber F s).card ≤ 2 := by
  have e := capacityAt F s (fiber F s) (two F hs).2 (by
    intro i hi k hk n
    by_contra h
    exact n ((mem_filter.mp hi).2 ▸ (show k ∈ supp F i from mem_filter.mpr ⟨hk,h⟩)))
    (fun i hi => (info F (mem_filter.mp hi).1).2.2.1) (by
      intro i hi j hj _
      rw [(info F (mem_filter.mp hi).1).2.1]; norm_num)
  rwa [(two F hs).1] at e

variable [AddCommGroup α] [Fintype α] [DecidableEq α] (label : ι → α)

theorem maximum (H : Checks F label) :
    (occupied F).card ≤ pairs F label := by
  obtain ⟨col,loc⟩ := assign F label H
  have e (s : Finset ι) : ∃ a : α, s ∈ occupied F → ∀ k ∈ s, label k = a := by
    by_cases h : s ∈ occupied F
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact ⟨col i,fun _ k hk => loc i (info F hi).2.2.1 k
        (mem_filter.mp hk).1 (mem_filter.mp hk).2⟩
    exact ⟨0,fun hs => (h hs).elim⟩
  choose g hg using e
  have h (a : α) : ((occupied F).filter fun s => g s = a).card ≤
      (F.p.filter fun k => label k = a).card / 2 := by
    let S := (occupied F).filter fun s => g s = a
    have sub : S.biUnion id ⊆ F.p.filter fun k => label k = a := by
      intro k hk
      obtain ⟨s,hs,t⟩ := mem_biUnion.mp hk
      obtain ⟨u,v⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨(two F u).2 t,(hg s u k t).trans v⟩
    have w := card_le_card sub
    rw [card_biUnion (show (S : Set (Finset ι)).PairwiseDisjoint id from
      fun s hs t ht => separate F (mem_filter.mp hs).1 (mem_filter.mp ht).1),
      sum_congr (s₁ := S) (f := fun s => (id s).card) rfl (fun s hs => (two F (mem_filter.mp hs).1).1),sum_const,smul_eq_mul] at w
    change S.card ≤ _
    omega
  have t := sum_le_sum (s := univ) fun a _ => h a
  rw [sum_card_fiberwise_eq_card_filter] at t
  simpa [pairs] using t

theorem saturated (H : Checks F label) (h : F.A.det^2 ≤ optimum F label) :
    (occupied F).card = pairs F label ∧ ∀ s ∈ occupied F, (fiber F s).card = 2 := by
  have e : ∑ s ∈ occupied F, (fiber F s).card = 2*pairs F label := by
    unfold fiber
    rw [sum_card_fiberwise_eq_card_filter,occupied,filter_true_of_mem
      (fun i hi => mem_image_of_mem (supp F) hi)]
    exact ((binaryBound F label H).2 h).1
  have u := sum_le_sum (s := occupied F) (fun s hs => atMost F hs)
  have t : ∑ _ ∈ occupied F, (2:ℕ) = (occupied F).card*2 := by simp
  have a := maximum F label H
  have l : (occupied F).card = pairs F label := by omega
  exact ⟨l,(sum_eq_sum_iff_of_le (s := occupied F) (fun s hs => atMost F hs)).mp
    (by rw [e,t,l,mul_comm])⟩

theorem off (H : Checks F label) (h : F.A.det^2 ≤ optimum F label)
    (s : Finset ι) (hs : s ∈ occupied F) (k : ι) (hk : k ∈ s)
    (i : ι) (hi : i ∉ fiber F s) : F.A k i = 0 := by
  have t (j : ι) (hj : j ∈ fiber F s) : F.A k j ^ 2/F.c j = 1/2 := by
    obtain ⟨w,v⟩ := mem_filter.mp hj
    have e := info F w
    rw [e.2.1]
    rcases unit F j (by linarith [e.2.2.1]) k (v.symm ▸ hk) with g|g <;> norm_num [g]
  have a := rows F k ((two F hs).2 hk)
  have l := sum_le_sum_of_subset_of_nonneg (subset_univ (insert i (fiber F s)))
    (f := fun j => F.A k j ^ 2/F.c j) (fun j _ _ => div_nonneg (sq_nonneg _) (F.pos j).le)
  rw [a,sum_insert hi,sum_congr rfl t,sum_const,(saturated F label H h).2 s hs] at l
  norm_num at l
  by_contra n
  linarith [div_pos (sq_pos_of_ne_zero n) (F.pos i)]
end CodeLattices.Edges
