module

public import CodeLattices.BinaryCode

@[expose] public section
noncomputable section
open Classical
namespace CodeLattices.ZeroAxes
open Finset Distribution BinaryCode Classification Matching Minimizers Geometry Module Index Minors
variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Frame ι)

def axis (k i : ι) := F.c i = 1 ∧ (F.A k i = 1 ∨ F.A k i = -1) ∧
    (∀ l, l ≠ k → F.A l i = 0) ∧ (∀ j, j ≠ i → F.A k j = 0)

theorem single (k i : ι) (hk : k ∈ F.p) (e : F.A k i ^ 2 = 1) (c : F.c i = 1)
    (off : ∀ l, l ≠ k → F.A l i = 0) : axis F k i := by
  refine ⟨c,sq_eq_one_iff.mp e,off,fun j n => ?_⟩
  have t := rows F k hk
  rw [← sum_erase_add _ _ (mem_univ i),c,e,div_one] at t
  have h := single_le_sum (f := fun a => F.A k a ^ 2/F.c a)
    (fun a _ => div_nonneg (sq_nonneg _) (F.pos a).le)
    (mem_erase.mpr ⟨n,mem_univ j⟩ : j ∈ univ.erase i)
  by_contra g
  linarith [div_pos (sq_pos_of_ne_zero g) (F.pos j)]

theorem restored (P : Finset ι) (sub : P ⊆ F.p) (k : ι) (hk : k ∈ F.p) (nk : k ∉ P)
    (h : ∀ i, q (shrink F P sub) i = 0 ∨ q (shrink F P sub) i = 1)
    (det : helper (shrink F P sub) = 1) : ∃ i, axis F k i := by
  let G := shrink F P sub
  let H := shrink F (insert k P) (insert_subset hk sub)
  have e := factor G h
  have d := e.2
  rw [det,mul_one] at d
  have t : ∑ s, weight H s ≠ 0 := by rw [weight,total]; exact one_ne_zero
  obtain ⟨s,_,hs⟩ := exists_ne_zero_of_sum_ne_zero t
  obtain ⟨w,l⟩ := primaryBound H s hs
  have v : active G ⊆ s := by
    intro i hi
    have g := (mem_filter.mp hi).2
    have a : q H i = 1 := by
      apply Moduli.pureQ
      ext j
      by_cases z : j ∈ insert k P
      · change (mask (insert k P) * F.A) j i = F.A j i
        rw [maskL,ite_eq_left z]
      have r : F.A j i = 0 := Splitting.pure G i g j (fun t => z (mem_insert_of_mem t))
      change (mask (insert k P) * F.A) j i = F.A j i
      rw [maskL,ite_eq_right z,r]
    by_contra n
    have b := complementaryBound H s hs
    rw [prod_eq_zero (mem_compl.mpr n) (sub_eq_zero.mpr a.symm)] at b
    exact w.not_ge b
  have u := card_sdiff_of_subset v
  rw [size H s hs,e.1] at u
  change (s \ active G).card = (insert k P).card - P.card at u
  rw [card_insert_of_notMem nk,Nat.add_sub_cancel_left] at u
  obtain ⟨i,hi⟩ := card_eq_one.mp u
  obtain ⟨si,ng⟩ := mem_sdiff.mp (show i ∈ s \ active G by simp [hi])
  have z : q G i = 0 := (h i).resolve_right (fun a => ng (mem_filter.mpr ⟨mem_univ _,a⟩))
  have ab (j : ι) (hj : j ∈ P) : F.A j i = 0 := Splitting.inactive G i z j hj
  have prod : (∏ j ∈ s, H.c j) = F.c i*F.A.det^2 := by
    have r := prod_sdiff (f := G.c) v
    rw [hi,prod_singleton,← d] at r
    exact r.symm
  have le : F.c i ≤ 1 := by
    have a := price H s hs
    rw [prod] at a
    have nn (t : Finset ι) (_ : t ∈ univ) : 0 ≤ weight H t := by
      by_cases b : weight H t = 0
      · exact b.ge
      exact (primaryBound H t b).1.le
    have b : weight H s ≤ 1 := (single_le_sum nn (mem_univ s)).trans_eq (total (kernel H))
    have r := mul_le_mul_of_nonneg_left b (sq_nonneg H.A.det)
    apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (nonsingular F))
    rw [one_mul]
    exact a.trans (r.trans_eq (mul_one _))
  have p := lt_of_le_of_ne (rangeQ H i).1
    (prod_ne_zero_iff.mp (w.trans_le l).ne' i si).symm
  have a : q H i * F.c i = F.A k i ^ 2 := by
    have g := Distribution.length H i
    change q H i * F.c i = ∑ j ∈ insert k P, F.A j i ^ 2 at g
    rw [sum_insert nk,sum_eq_zero (fun j hj => by rw [ab j hj]; norm_num),add_zero] at g
    exact g
  have one : 1 ≤ F.A k i ^ 2 := by
    obtain ⟨m,hm⟩ := F.intA k i
    have t := mul_pos p (F.pos i)
    rw [a,hm] at t
    rw [hm]
    have u : 0 < m^2 := by exact_mod_cast t
    exact_mod_cast (show 1 ≤ m^2 by omega)
  have b := mul_le_of_le_one_left (F.pos i).le (rangeQ H i).2
  have c : F.c i = 1 := by linarith
  have q1 : q H i = 1 := by rw [c,mul_one] at a; linarith [(rangeQ H i).2]
  refine ⟨i,single F k i hk (by linarith) c (fun j n => ?_)⟩
  by_cases t : j ∈ P
  · exact ab j t
  exact Splitting.pure H i q1 j (show j ∉ insert k P by simp [n,t])

theorem binary (B : AddSubgroup (↥F.p → ZMod 2))
    (N : AddSubgroup (ι → ℤ)) (b : Basis ι ℤ N)
    (h : coordinates F N b) (sub : N ≤ ambient F B)
    (opt : Nat.card B = 2^savings F B * N.relIndex (ambient F B)) :
    ∀ k ∈ F.p, Moduli.label F B k = 0 → ∃ i, axis F k i := by
  obtain ⟨r,d⟩ := (equality F B N b h sub).mp opt
  intro k hk z
  exact restored F (live F B) (filter_subset _ _) k hk (by simp [live,z])
    (fun i => (r.2 i).imp_right And.left) d
end CodeLattices.ZeroAxes
