module

public import CodeLattices.Coordinates
public import CodeLattices.Moduli

@[expose] public section
noncomputable section
namespace CodeLattices.Realization
open Matrix Finset Construction DualIndex
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  (C : AddSubgroup (ι → ZMod 2)) (f : ι → α)

def count (s : Finset ι) := ∑ a, (s.filter fun i => f i = a).card / 2

omit [Fintype ι] in
theorem step (s : Finset ι) (i j : ι) (n : i ≠ j) (a : i ∉ s) (b : j ∉ s)
    (h : f i = f j) : count f (insert i (insert j s)) = count f s + 1 := by
  have e (k : α) : ((insert i (insert j s)).filter fun r => f r = k).card / 2 =
      (s.filter fun r => f r = k).card / 2 + if f j = k then 1 else 0 := by
    rw [filter_insert,filter_insert,h]
    by_cases g : f j = k
    · rw [ite_eq_left g,ite_eq_left g,ite_eq_left g,
        card_insert_of_notMem (by simp [n,a]),card_insert_of_notMem (by simp [b])]
      omega
    simp [g]
  unfold count
  simp_rw [e,sum_add_distrib]
  simp

def supported (s : Finset ι) (x : ι → ℤ) := ∀ k ∉ s, x k = 0
def valid (s : Finset ι) (v : ι → ι → ℤ) :=
  (∀ i ∈ s, supported s (v i) ∧ reduce 2 (v i) ∈ C) ∧
  (∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ⬝ᵥ v j = 0) ∧
  (∏ i ∈ s, v i ⬝ᵥ v i) * (4:ℤ)^(count f s) = 4^s.card

theorem build (pairs : ∀ i j, i ≠ j → f i = f j →
    Pi.single i (1:ZMod 2)+Pi.single j 1 ∈ C) (s : Finset ι) :
    ∃ v, valid C f s v := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
  by_cases h : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ f i = f j
  · obtain ⟨i,hi,j,hj,n,g⟩ := h
    let t := (s.erase i).erase j
    have a : i ∉ t := by simp [t]
    have b : j ∉ t := by simp [t]
    have e : insert i (insert j t) = s := by
      rw [show insert j t = s.erase i by
        exact insert_erase (mem_erase.mpr ⟨n.symm,hj⟩), insert_erase hi]
    obtain ⟨v,l,r,w⟩ := ih t (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi))
    let x : ι → ℤ := Pi.single i 1+Pi.single j 1
    let y : ι → ℤ := Pi.single i 1-Pi.single j 1
    let V (k : ι) := if k=i then x else if k=j then y else v k
    have vi : V i = x := by simp [V]
    have vj : V j = y := by simp [V,n.symm]
    have vt (k : ι) (hk : k ∈ t) : V k = v k := by
      have u : k ≠ i := by rintro rfl; contradiction
      have z : k ≠ j := by rintro rfl; contradiction
      simp [V,u,z]
    have p (k : ι) : reduce 2 (Pi.single k 1) = Pi.single k 1 := by
      ext l
      by_cases w : l=k <;> simp [reduce,w]
    have z : -(Pi.single j 1 : ι → ZMod 2) = Pi.single j 1 := by
      ext k; exact (show ∀ z : ZMod 2, -z=z by decide) _
    have di (k : ι) (hk : k ∈ t) : x ⬝ᵥ v k = 0 ∧ y ⬝ᵥ v k = 0 := by
      simp [x,y,add_dotProduct,sub_dotProduct,(l k hk).1 i a,(l k hk).1 j b]
    have xy : x ⬝ᵥ y = 0 := by simp [x,y,n,n.symm]
    have xx : x ⬝ᵥ x = 2 := by norm_num [x,add_dotProduct,n,n.symm]
    have yy : y ⬝ᵥ y = 2 := by norm_num [y,sub_dotProduct,n,n.symm]
    rw [← e]
    refine ⟨V,?_,?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · rw [vi]
        exact ⟨by intro l hl; simp at hl; simp [x,hl.1,hl.2.1],
          by unfold x; rw [map_add,p,p]; exact pairs _ _ n g⟩
      rcases mem_insert.mp hk with rfl|hk
      · rw [vj]
        exact ⟨by intro l hl; simp at hl; simp [y,hl.1,hl.2.1],
          by unfold y; rw [map_sub,p,p,sub_eq_add_neg,z]; exact pairs _ _ n g⟩
      rw [vt k hk]
      exact ⟨fun r hr => (l k hk).1 r (fun u => hr (by simp [u])),(l k hk).2⟩
    · intro k hk m hm ne
      simp only [mem_insert] at hk hm
      rcases hk with rfl|rfl|hk
      · rw [vi]
        rcases hm with rfl|rfl|hm
        · contradiction
        · rw [vj,xy]
        rw [vt m hm,(di m hm).1]
      · rw [vj]
        rcases hm with rfl|rfl|hm
        · rw [vi,dotProduct_comm,xy]
        · contradiction
        rw [vt m hm,(di m hm).2]
      rw [vt k hk]
      rcases hm with rfl|rfl|hm
      · rw [vi,dotProduct_comm,(di k hk).1]
      · rw [vj,dotProduct_comm,(di k hk).2]
      rw [vt m hm,r _ hk _ hm ne]
    · have u : i ∉ insert j t := by simp [n,a]
      rw [step f t i j n a b g,prod_insert u,prod_insert b,vi,vj,xx,yy,
        card_insert_of_notMem u,card_insert_of_notMem b,prod_congr rfl
          (fun k hk => congrArg (fun x => x ⬝ᵥ x) (vt k hk))]
      rw [pow_succ,pow_succ,pow_succ]
      linear_combination 16*w
  have z : count f s = 0 := by
    apply sum_eq_zero
    intro a _
    have t : (s.filter fun k => f k = a).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨u,g⟩ := mem_filter.mp hi
      obtain ⟨v,l⟩ := mem_filter.mp hj
      by_contra n
      exact h ⟨i,u,j,v,n,g.trans l.symm⟩
    omega
  refine ⟨fun i => Pi.single i 2,?_,?_,?_⟩
  · intro i hi
    constructor
    · intro k hk; simp [show k ≠ i by rintro rfl; contradiction]
    apply axes_le
    exact (axes _).mpr ⟨Pi.single i 1,by intro j; by_cases g : j=i <;> simp [g]⟩
  · intro i _ j _ ne; simp [ne]
  norm_num [z]

omit [Fintype α] [DecidableEq α] in
theorem contained (A : Matrix ι ι ℤ) (mem : ∀ i, reduce 2 (A.col i) ∈ C) :
    DualIndex.lattice A ≤ Construction.lattice C := by
  rintro _ ⟨v,rfl⟩
  have h : toLin' A v = ∑ i, v i • A.col i := by
    ext j
    simp [toLin'_apply,mulVec,dotProduct,Finset.sum_apply,Matrix.col,mul_comm]
  rw [h]
  exact (Construction.lattice C).sum_mem fun i _ =>
    (Construction.lattice C).zsmul_mem (mem i) _

theorem attain (pairs : ∀ i j, i ≠ j → f i = f j →
    Pi.single i (1:ZMod 2)+Pi.single j 1 ∈ C) (s : Finset ι)
    (free : ∀ j ∉ s, Pi.single j (1:ZMod 2) ∈ C) :
    ∃ A : Matrix ι ι ℤ, A.det ≠ 0 ∧ DualIndex.lattice A ≤ Construction.lattice C ∧
      (∀ i j, i ≠ j → (Aᵀ*A) i j = 0) ∧ A.det^2 * 4^(count f s) = 4^s.card := by
  obtain ⟨v,l,r,w⟩ := build C f pairs s
  let a (j : ι) := if j ∈ s then v j else Pi.single j (1:ℤ)
  let A : Matrix ι ι ℤ := Matrix.of fun k j => a j k
  have g (i j : ι) : (Aᵀ*A) i j = a i ⬝ᵥ a j := rfl
  have ort (i j : ι) (n : i ≠ j) : (Aᵀ*A) i j = 0 := by
    rw [g]
    by_cases u : i ∈ s <;> by_cases t : j ∈ s
    · simpa [a,u,t] using r i u j t n
    · simp [a,u,t,(l i u).1 j t]
    · simp [a,u,t,(l j t).1 i u]
    simp [a,u,t,n]
  have gram : Aᵀ*A = diagonal (fun i => a i ⬝ᵥ a i) := by
    ext i j
    by_cases n : i=j
    · subst j; rw [diagonal_apply_eq,g]
    rw [ort i j n,diagonal_apply_ne _ n]
  have d := congrArg Matrix.det gram
  rw [det_mul,det_transpose,← sq,det_diagonal,← prod_subset (subset_univ s) (by
    intro i _ hi; simp [a,hi]), prod_congr rfl (g := fun i => v i ⬝ᵥ v i)
      (fun i hi => by simp [a,hi])] at d
  rw [← d] at w
  refine ⟨A,?_,contained C A ?_,ort,w⟩
  · intro z
    rw [z,zero_pow (by decide),zero_mul] at w
    exact (pow_ne_zero _ (by norm_num : (4:ℤ)≠0)) w.symm
  intro i
  change reduce 2 (a i) ∈ C
  by_cases h : i ∈ s
  · simpa [a,h] using (l i h).2
  have e : reduce 2 (a i) = Pi.single i 1 := by
    ext j
    by_cases t : j=i <;> simp [reduce,a,h,t]
  rw [e]
  exact free i h
end CodeLattices.Realization
