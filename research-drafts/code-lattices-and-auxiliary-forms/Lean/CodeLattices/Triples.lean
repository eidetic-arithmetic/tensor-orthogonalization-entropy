module

public import CodeLattices.Radical

@[expose] public section
noncomputable section
namespace CodeLattices.Triples
open Finset Distribution Geometry Binary Radical
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup α]

omit [Fintype ι] in
theorem overlap (S T : Finset ι) (s : S.card = 3) (t : T.card = 3)
    (n : (S ∩ T).card = 2) (f : ι → α) (hs : ∑ a ∈ S, f a = 0)
    (ht : ∑ a ∈ T, f a = 0) :
    ∃ c ∈ S, c ∉ T ∧ ∃ d ∈ T, d ∉ S ∧ f c = f d ∧ S \ T = {c} ∧ T \ S = {d} := by
  have u : S \ (S ∩ T) = S \ T := by ext; simp
  have v : T \ (S ∩ T) = T \ S := by ext; simp
  have a := card_sdiff_of_subset (inter_subset_left (s₁ := S) (s₂ := T))
  have b := card_sdiff_of_subset (inter_subset_right (s₁ := S) (s₂ := T))
  rw [u,s,n] at a
  rw [v,t,n] at b
  obtain ⟨c,hc⟩ := card_eq_one.mp a
  obtain ⟨d,hd⟩ := card_eq_one.mp b
  have l := mem_sdiff.mp (show c ∈ S \ T by simp [hc])
  have r := mem_sdiff.mp (show d ∈ T \ S by simp [hd])
  refine ⟨c,l.1,l.2,d,r.1,r.2,?_,hc,hd⟩
  have e := sum_sdiff (inter_subset_left (s₁ := S) (s₂ := T)) (f := f)
  have g := sum_sdiff (inter_subset_right (s₁ := S) (s₂ := T)) (f := f)
  rw [u,hc,sum_singleton,hs] at e
  rw [v,hd,sum_singleton,ht] at g
  exact add_right_cancel (e.trans g.symm)

omit [Fintype ι] in
theorem forced (S T U : Finset ι) (c d : ι) (hc : c ∈ U)
    (s : S \ T = {c}) (t : T \ S = {d})
    (a : (U ∩ S).card = 2) (b : (U ∩ T).card = 0 ∨ (U ∩ T).card = 2) : d ∈ U := by
  have one : (U ∩ S) \ (U ∩ T) = {c} := by
    have h : (U ∩ S) \ (U ∩ T) = U ∩ (S \ T) := by ext; simp; tauto
    rw [h,s,inter_singleton_of_mem hc]
  have two : (U ∩ T) \ (U ∩ S) = U ∩ {d} := by
    rw [← t]; ext; simp; tauto
  have e := card_sdiff_add_card_inter (U ∩ S) (U ∩ T)
  have g := card_sdiff_add_card_inter (U ∩ T) (U ∩ S)
  rw [one,card_singleton,a] at e
  rw [two,inter_comm (U ∩ T)] at g
  by_contra h
  rw [inter_singleton_of_notMem h,card_empty] at g
  omega

variable (F : Frame ι)
def supp (i : ι) := F.p.filter fun k => F.A k i ≠ 0

theorem unit (i : ι) (small : q F i*F.c i < 4) (k : ι) (hk : k ∈ supp F i) :
    F.A k i = 1 ∨ F.A k i = -1 := by
  obtain ⟨z,hz⟩ := F.intA k i
  have h := single_le_sum (f := fun j => F.A j i ^ 2) (fun _ _ => sq_nonneg _)
    (mem_filter.mp hk).1
  rw [← Distribution.length,hz] at h
  have l : z^2 < 4 := by exact_mod_cast (h.trans_lt small)
  have n := (mem_filter.mp hk).2
  rw [hz] at n ⊢
  have a : z ≠ 0 := by exact_mod_cast n
  have w : z = 1 ∨ z = -1 := by
    by_contra! b
    rcases (show z ≤ -2 ∨ 2 ≤ z by omega) with v|v <;> nlinarith
  exact_mod_cast w

theorem cardinal (i : ι) (small : q F i*F.c i < 4) :
    ((supp F i).card:ℝ) = q F i*F.c i := by
  rw [Distribution.length,← sum_subset (filter_subset (fun k => F.A k i ≠ 0) F.p)
    (by intro k h hn; simp only [mem_filter,h,true_and,not_not] at hn; simp [hn])]
  symm
  calc
    _ = ∑ _ ∈ supp F i, (1:ℝ) := by
      apply sum_congr rfl
      intro k hk
      rcases unit F i small k hk with h|h <;> simp [h]
    _ = _ := by simp

def three (i : ι) := triple (q F i) (F.c i) = 1

theorem size3 (i : ι) (h : three F i) : (supp F i).card = 3 := by
  have t := ((tripleLive F i).mp h).2
  have f := cardinal F i (by linarith)
  rw [t] at f
  exact_mod_cast f

theorem evenMeet (sh : shape F) (i j : ι) (a : three F i) (b : three F j) (n : i ≠ j) :
    (supp F i ∩ supp F j).card = 0 ∨ (supp F i ∩ supp F j).card = 2 := by
  let U := supp F i ∩ supp F j
  have k : U.card ≤ 3 := (card_le_card inter_subset_left).trans_eq (size3 F i a)
  have g := (tripleLive F i).mp a
  have h := (tripleLive F j).mp b
  have e : ∑ l ∈ U, F.A l i*F.A l j = 0 := by
    rw [← orthogonal F sh i j g.1 h.1 n]
    apply sum_subset (inter_subset_left.trans (filter_subset _ _))
    intro l hl hn
    by_cases w : F.A l i = 0
    · simp [w]
    have t : F.A l j = 0 := by
      by_contra v
      exact hn (mem_inter.mpr ⟨mem_filter.mpr ⟨hl,w⟩,mem_filter.mpr ⟨hl,v⟩⟩)
    rw [t,mul_zero]
  let V := U.filter fun l => F.A l i*F.A l j = 1
  have z : ∑ l ∈ U, F.A l i*F.A l j = 2*(V.card:ℝ)-U.card := by
    have t (l : ι) (hl : l ∈ U) : F.A l i*F.A l j =
        2*(if F.A l i*F.A l j = 1 then (1:ℝ) else 0)-1 := by
      rcases unit F i (by linarith [g.2]) l (mem_inter.mp hl).1 with x|x <;>
        rcases unit F j (by linarith [h.2]) l (mem_inter.mp hl).2 with y|y <;> norm_num [x,y]
    rw [sum_congr rfl t,sum_sub_distrib,← mul_sum,sum_boole,sum_const,nsmul_eq_mul,mul_one]
  have t : 2*V.card = U.card := by exact_mod_cast (sub_eq_zero.mp (z.symm.trans e))
  change U.card = 0 ∨ U.card = 2
  omega

theorem privateCoordinate (sh : shape F) (label : ι → α)
    (check : ∀ i, three F i → ∑ k ∈ supp F i, label k = 0)
    (distinct : ∀ i, three F i → Set.InjOn label (supp F i : Set ι)) : privateRows F := by
  intro i hi
  have u := unit F i (by linarith [((tripleLive F i).mp hi).2])
  by_cases h : ∃ j, j ≠ i ∧ three F j ∧ (supp F i ∩ supp F j).card = 2
  · obtain ⟨j,n,hj,m⟩ := h
    obtain ⟨c,ci,cj,d,dj,di,eq,s,t⟩ := overlap _ _ (size3 F i hi) (size3 F j hj)
      m label (check i hi) (check j hj)
    refine ⟨c,(mem_filter.mp ci).1,u c ci,?_⟩
    intro k ne hk
    by_contra nz
    have ck : c ∈ supp F k := mem_filter.mpr ⟨(mem_filter.mp ci).1,nz⟩
    have v : k ≠ j := by rintro rfl; contradiction
    have a := (evenMeet F sh k i hk hi ne).resolve_left
      (card_ne_zero.mpr ⟨c,mem_inter.mpr ⟨ck,ci⟩⟩)
    have dk := forced _ _ _ c d ck s t a (evenMeet F sh k j hk hj v)
    exact di ((distinct k hk ck dk eq) ▸ ci)
  obtain ⟨c,ci⟩ := card_pos.mp (show 0 < (supp F i).card by rw [size3 F i hi]; decide)
  refine ⟨c,(mem_filter.mp ci).1,u c ci,?_⟩
  intro j ne hj
  by_contra nz
  have cj : c ∈ supp F j := mem_filter.mpr ⟨(mem_filter.mp ci).1,nz⟩
  exact h ⟨j,ne,hj,(evenMeet F sh i j hi hj ne.symm).resolve_left
    (card_ne_zero.mpr ⟨c,mem_inter.mpr ⟨ci,cj⟩⟩)⟩
end CodeLattices.Triples
