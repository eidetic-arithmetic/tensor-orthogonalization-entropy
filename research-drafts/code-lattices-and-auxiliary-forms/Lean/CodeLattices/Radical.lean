module

public import CodeLattices.Matching

@[expose] public section
noncomputable section
namespace CodeLattices.Radical
open Matrix Finset Distribution Geometry Binary
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem full (A : Matrix κ ι (ZMod 3)) (d : ι → ZMod 3)
    (gram : ∀ i j, (Aᵀ*A) i j = if i = j then d i else 0)
    (priv : ∀ i, d i = 0 → ∃ r, A r i ≠ 0 ∧ ∀ j, j ≠ i → d j = 0 → A r j = 0)
    :
    A.rank = Fintype.card ι := by
  rw [rank_eq_finrank_span_cols,eq_comm]
  apply linearIndependent_iff_card_eq_finrank_span.mp
  rw [← mulVec_injective_iff]
  intro x y e
  have z : A *ᵥ (x-y) = 0 := by rw [mulVec_sub,e,sub_self]
  have g : Aᵀ*A = diagonal d := by ext i j; rw [gram,diagonal_apply]
  have u (i : ι) (h : d i ≠ 0) : (x-y) i = 0 := by
    have t : diagonal d *ᵥ (x-y) = 0 := by rw [← g,← mulVec_mulVec,z,mulVec_zero]
    have a := congrFun t i
    rw [mulVec_diagonal,Pi.zero_apply] at a
    exact (mul_eq_zero.mp a).resolve_left h
  apply sub_eq_zero.mp
  funext i
  by_cases h : d i = 0
  · obtain ⟨r,hr,other⟩ := priv i h
    have a : ∑ j, A r j * (x-y) j = 0 := congrFun z r
    rw [sum_eq_single_of_mem i (mem_univ _)] at a
    · exact (mul_eq_zero.mp a).resolve_left hr
    intro j _ ne
    by_cases w : d j = 0
    · rw [other j ne w,zero_mul]
    rw [u j w,mul_zero]
  exact u i h

theorem bound (A : Matrix κ ι (ZMod 3)) (d : ι → ZMod 3)
    (gram : ∀ i j, (Aᵀ*A) i j = if i = j then d i else 0)
    (priv : ∀ i, d i = 0 → ∃ r, A r i ≠ 0 ∧ ∀ j, j ≠ i → d j = 0 → A r j = 0) :
    Fintype.card ι + (univ.filter fun i => d i = 0).card ≤ Fintype.card κ := by
  have b := rank_mul_ge Aᵀ A
  have g : Aᵀ*A = diagonal d := by ext i j; rw [gram,diagonal_apply]
  rw [rank_transpose,full A d gram priv,g,rank_diagonal,
    Fintype.card_subtype_compl (fun i => d i = 0),Fintype.card_subtype] at b
  have t := card_filter_le univ (fun i => d i = 0)
  rw [card_univ] at t
  omega

variable (F : Frame ι)
def live := univ.filter fun i => q F i ≠ 0 ∧ rest (q F i) (F.c i) = 0

def shape := ∀ i, q F i = 0 ∨ q F i*F.c i = 2 ∨ q F i*F.c i = 3 ∨ 4 ≤ q F i*F.c i

theorem short (sh : shape F) (i : ι) (hi : i ∈ live F) :
    (1-q F i)*F.c i < 1 ∧ q F i*F.c i < 6 := by
  obtain ⟨n,r⟩ := (mem_filter.mp hi).2
  unfold rest at r
  split at r
  · contradiction
  rename_i h
  push Not at h
  rcases (sh i).resolve_left n with w|w|w
  · constructor <;> linarith [h.1 w]
  · constructor <;> linarith [h.2.1 w]
  constructor <;> nlinarith [(h.2.2 w).1,(h.2.2 w).2,(rangeQ F i).2,F.pos i]

theorem orthogonal (sh : shape F) (i j : ι) (hi : i ∈ live F) (hj : j ∈ live F)
    (n : i ≠ j) : dot F i j = 0 := by
  apply perpendicular F i j n
  have v := mul_nonneg (sub_nonneg.mpr (rangeQ F i).2) (F.pos i).le
  exact (mul_le_of_le_one_right v (short F sh j hj).1.le).trans_lt (short F sh i hi).1

theorem tripleLive (i : ι) : triple (q F i) (F.c i) = 1 ↔
    i ∈ live F ∧ q F i*F.c i = 3 := by
  by_cases w : q F i*F.c i = 3
  · have n : q F i ≠ 0 := by intro z; simp [z] at w
    by_cases h : F.c i < 4 <;> norm_num [live,triple,rest,w,h,n,not_lt.mp,not_le]
  simp [triple,w]

def privateRows := ∀ i, triple (q F i) (F.c i) = 1 → ∃ k ∈ F.p,
    (F.A k i = 1 ∨ F.A k i = -1) ∧
    ∀ j, j ≠ i → triple (q F j) (F.c j) = 1 → F.A k j = 0

theorem count (sh : shape F) (priv : privateRows F) :
    (live F).card + (univ.filter fun i => triple (q F i) (F.c i) = 1).card ≤ F.p.card := by
  choose Z hz using F.intA
  let X : Matrix ↥F.p ↥(live F) (ZMod 3) := Matrix.of fun k i => Z k i
  let W (i j : ↥(live F)) := ∑ k ∈ F.p, Z k i*Z k j
  have g (i j : ↥(live F)) : dot F i j = (W i j : ℝ) := by
    simp only [dot,W,hz,Int.cast_sum,Int.cast_mul]
  let d (i : ↥(live F)) := (W i i : ZMod 3)
  have e (i : ↥(live F)) : d i = 0 ↔ triple (q F i) (F.c i) = 1 := by
    have v := g i i
    rw [self] at v
    rw [tripleLive,and_iff_right i.property,v]
    have l := (short F sh i i.property).2
    rw [v] at l
    have u := mul_pos (lt_of_le_of_ne (rangeQ F i).1 (mem_filter.mp i.property).2.1.symm)
      (F.pos i)
    rw [v] at u
    have a : 0 < W i i := by exact_mod_cast u
    have b : W i i < 6 := by exact_mod_cast l
    unfold d
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_cast
    omega
  have gram (i j : ↥(live F)) : (Xᵀ*X) i j = if i=j then d i else 0 := by
    have t : (Xᵀ*X) i j = (W i j : ZMod 3) := by
      unfold W
      rw [← sum_attach F.p,Matrix.mul_apply]
      simp only [X,transpose_apply,of_apply,Int.cast_sum,Int.cast_mul]
      rfl
    rw [t]
    split
    · subst j; rfl
    rename_i h
    have l := orthogonal F sh i j i.property j.property (Subtype.val_injective.ne h)
    rw [g] at l
    rw [show W i j = 0 by exact_mod_cast l,Int.cast_zero]
  have a := bound X d gram (by
    intro i h
    obtain ⟨k,hk,n,o⟩ := priv i ((e i).mp h)
    refine ⟨⟨k,hk⟩,?_,?_⟩
    · rw [hz] at n
      have t : Z k i = 1 ∨ Z k i = -1 := by exact_mod_cast n
      change (Z k i : ZMod 3) ≠ 0
      rcases t with v|v <;> rw [v] <;> decide
    · intro j ne z
      have t := o j (Subtype.val_injective.ne ne) ((e j).mp z)
      rw [hz] at t
      change (Z k j : ZMod 3) = 0
      rw [show Z k j = 0 by exact_mod_cast t,Int.cast_zero])
  have eq : (univ.filter fun i => d i = 0).card =
      (univ.filter fun i => triple (q F i) (F.c i) = 1).card := by
    apply card_bij (fun i _ => i.val)
    · intro i hi; exact mem_filter.mpr ⟨mem_univ _,(e i).mp (mem_filter.mp hi).2⟩
    · intro i _ j _ h; exact Subtype.ext h
    intro i hi
    have h := (mem_filter.mp hi).2
    let j : ↥(live F) := ⟨i,((tripleLive F i).mp h).1⟩
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,(e j).mpr h⟩,rfl⟩
  rwa [eq,Fintype.card_coe,Fintype.card_coe] at a

theorem rankMass (sh : shape F) (priv : privateRows F) :
    ∑ i, triple (q F i) (F.c i) ≤ ∑ i, rest (q F i) (F.c i) := by
  have h := count F sh priv
  have b : ((live F).card:ℝ) + (∑ i, triple (q F i) (F.c i)) ≤ F.p.card := by
    have e (i : ι) : triple (q F i) (F.c i) =
        if triple (q F i) (F.c i) = 1 then (1:ℝ) else 0 := by
      unfold triple; split <;> norm_num
    rw [sum_congr rfl (fun i _ => e i),sum_boole]
    exact_mod_cast h
  have l : ∑ i, q F i ≤ ((live F).card:ℝ) + ∑ i, rest (q F i) (F.c i) := by
    rw [live,← sum_boole (fun i => q F i ≠ 0 ∧ rest (q F i) (F.c i) = 0) univ,
      ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold rest
    split <;> by_cases z : q F i = 0 <;> simp [z,(rangeQ F i).2]
  rw [mass] at l
  linarith
end CodeLattices.Radical
