module

public import CodeLattices.Index

@[expose] public section
noncomputable section
namespace CodeLattices.Moduli
open Finset Distribution Classification Matching Minimizers Module Index Construction
open Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Frame ι)
  (N : AddSubgroup (ι → ℤ)) (b : Basis ι ℤ N)
  {m : ℕ} (C : AddSubgroup (↥F.p → ZMod m))

def minimumAt (w : ℤ) := ∀ x : ↥F.p → ℤ, reduce m x ∈ C → reduce m x ≠ 0 →
  w ≤ lengthSq x

theorem lift (h : coordinates F N b) (sub : N ≤ ambient F C)
    (w : ℤ) (le : w ≤ (m:ℤ)^2) (mn : minimumAt F C w) (i : ι) (p : 0 < q F i) :
    (w:ℝ) ≤ q F i*F.c i := by
  let x : ↥F.p → ℤ := fun k => (b i).val k
  have e : q F i*F.c i = (lengthSq x:ℝ) := by
    rw [Distribution.length,← sum_attach F.p]
    unfold coordinates at h
    simp only [lengthSq,x,Int.cast_sum,Int.cast_pow,h]
    rfl
  have n : x ≠ 0 := by
    intro t
    have a := mul_pos p (F.pos i)
    rw [e,t] at a
    simp [lengthSq] at a
  have g : w ≤ lengthSq x := by
    by_cases z : reduce m x = 0
    · exact le.trans (axisMinimum (AddMonoidHom.mem_ker.mpr z) n)
    exact mn x (sub (b i).property) z
  rw [e]
  exact_mod_cast g

theorem unitScale (h : coordinates F N b) (sub : N ≤ ambient F C) (hm : 2 ≤ m) :
    Nat.card C ≤ N.relIndex (ambient F C) ↔ ((m:ℝ)^2)^F.p.card ≤ F.A.det^2 := by
  simpa using (translate F N b C h sub (by omega) 1 (by decide)).symm

theorem unitEq (h : coordinates F N b) (sub : N ≤ ambient F C) (hm : 2 ≤ m) :
    Nat.card C = N.relIndex (ambient F C) ↔ ((m:ℝ)^2)^F.p.card = F.A.det^2 := by
  have t := scale F N b C h sub
  have pp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have cp : 0 < Nat.card C := Nat.pos_of_ne_zero (fun e => by
    have u := volume F C
    rw [e,mul_zero] at u; exact (pow_pos (show 0 < m by omega) F.p.card).ne u)
  rw [mul_pow,← pow_mul,mul_comm F.p.card 2,pow_mul] at t
  constructor
  · intro a
    rw [← a,mul_comm] at t
    exact mul_right_cancel₀ (show (Nat.card C:ℝ)^2 ≠ 0 by positivity) t
  intro a
  rw [← a,mul_comm] at t
  have u := mul_left_cancel₀ (show ((m:ℝ)^2)^F.p.card ≠ 0 by positivity) t
  exact_mod_cast (sq_eq_sq₀ (by positivity) (by positivity)).mp u.symm

def split (B : ℝ) := helper F = 1 ∧ ∀ i, q F i = 0 ∨ q F i = 1 ∧ F.c i = B

def pickEq (i : ι) := (Minors.mask F.p * F.A).col i = F.A.col i

theorem pureQ (i : ι) (g : pickEq F i) : q F i = 1 := by
  have e : (kernel F).col i = (F.A⁻¹ * F.A).col i := by
    ext j
    simp only [kernel,Matrix.col]
    exact sum_congr rfl fun k _ => congrArg (fun x => F.A⁻¹ j k * x) (congrFun g k)
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (nonsingular F))] at e
  simpa [Matrix.col,q] using congrFun e i

theorem noShort (h : coordinates F N b) (sub : N ≤ ambient F C) (hm : 2 ≤ m)
    (ns : ∀ i, 0 < q F i → (m:ℝ)^2 ≤ F.c i) :
    Nat.card C ≤ N.relIndex (ambient F C) ∧
    (Nat.card C = N.relIndex (ambient F C) ↔ split F ((m:ℝ)^2)) := by
  have hb : (4:ℝ) ≤ (m:ℝ)^2 := by nlinarith [show (2:ℝ) ≤ m by exact_mod_cast hm]
  have pp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have f := Splitting.noShort F hb ns
  rw [unitScale F N b C h sub hm,unitEq F N b C h sub hm]
  refine ⟨(one_le_div (by positivity)).mp f.1,?_⟩
  have calcDet (r : ∀ i, q F i = 0 ∨ q F i = 1 ∧ F.c i = (m:ℝ)^2) :
      F.A.det^2 = ((m:ℝ)^2)^F.p.card * helper F := by
    obtain ⟨u,t⟩ := factor F (fun i => (r i).imp_right And.left)
    have v (i : ι) (hi : i ∈ active F) : F.c i = (m:ℝ)^2 :=
      ((r i).resolve_left (by linarith [(mem_filter.mp hi).2])).2
    rw [t,prod_congr rfl v,prod_const,u]
  constructor
  · intro e
    have s := f.2 ((div_le_one (by positivity)).mpr e.ge)
    have r (i : ι) : q F i = 0 ∨ q F i = 1 ∧ F.c i = (m:ℝ)^2 := by
      rcases s i with z|⟨u,v⟩
      · have t := Distribution.length F i
        rw [sum_eq_zero (fun j hj => by rw [z j hj]; norm_num)] at t
        exact Or.inl ((mul_eq_zero.mp t).resolve_right (F.pos i).ne')
      have g : pickEq F i := by
        unfold pickEq
        ext k
        by_cases t : k ∈ F.p
        · simp [Matrix.col,Minors.maskL,t]
        simp [Matrix.col,Minors.maskL,t,u k t]
      have q1 := pureQ F i g
      rw [← Distribution.length,q1,one_mul] at v
      exact Or.inr ⟨q1,v⟩
    exact ⟨mul_left_cancel₀ (show ((m:ℝ)^2)^F.p.card ≠ 0 by positivity)
      (by rw [← calcDet r,← e,mul_one]),r⟩
  rintro ⟨t,r⟩
  rw [calcDet r,t,mul_one]

theorem fullMinimum (h : coordinates F N b) (sub : N ≤ ambient F C) (hm : 2 ≤ m)
    (mn : minimumAt F C ((m:ℤ)^2)) :
    Nat.card C ≤ N.relIndex (ambient F C) ∧
    (Nat.card C = N.relIndex (ambient F C) ↔ split F ((m:ℝ)^2)) := by
  apply noShort F N b C h sub hm
  intro i hi
  have e := lift F N b C h sub _ le_rfl mn i hi
  push_cast at e
  exact e.trans (mul_le_of_le_one_left (F.pos i).le (rangeQ F i).2)

variable (B : AddSubgroup (↥F.p → ZMod 2))
abbrev Syndrome := (↥F.p → ZMod 2) ⧸ B
def label (k : ι) : Syndrome F B :=
  if h : k ∈ F.p then QuotientAddGroup.mk' B (Pi.single ⟨k,h⟩ 1) else 0

theorem exponent (a : Syndrome F B) : a+a = 0 := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective a
  change QuotientAddGroup.mk' B x + QuotientAddGroup.mk' B x = 0
  have w : x+x = 0 := by
    ext i
    exact (show ∀ z : ZMod 2, z+z = 0 by decide) (x i)
  rw [← map_add,w,map_zero]

theorem parity (x : ↥F.p → ZMod 2) (hx : x ∈ B) :
    ∑ i : ↥F.p, (if x i ≠ 0 then label F B i else 0) = 0 := by
  have w : ∑ i, Pi.single i (x i) = x := by
    ext j
    simp [Pi.single_apply]
  rw [← (QuotientAddGroup.eq_zero_iff x).mpr hx]
  change _ = QuotientAddGroup.mk' B x
  conv_rhs => rw [← w,map_sum]
  apply sum_congr rfl
  intro i _
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (x i) with h|h <;>
    simp [label,i.property,h,hx]

theorem nonzero (mn : minimumAt F B 3) (k : ι) (hk : k ∈ F.p) : label F B k ≠ 0 := by
  let i : ↥F.p := ⟨k,hk⟩
  let x : ↥F.p → ℤ := Pi.single i 1
  have e : reduce 2 x = Pi.single i 1 := by
    ext j; by_cases h : j = i <;> simp [reduce,x,h]
  intro z
  simp only [label,dite_eq_left hk,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff] at z
  have g := mn x (e.symm ▸ z) (by rw [e]; intro n; simpa using congrFun n i)
  simp [lengthSq,x,Pi.single_apply] at g

theorem unique (mn : minimumAt F B 3) (i j : ↥F.p) (g : label F B i = label F B j) :
    i = j := by
  by_contra n
  simp only [label,dite_eq_left i.property,dite_eq_left j.property,QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_iff_sub_mem] at g
  let x : ↥F.p → ℤ := Pi.single i 1 - Pi.single j 1
  have e : reduce 2 x = Pi.single i 1 - Pi.single j 1 := by
    ext k; by_cases a : k = i <;> by_cases b : k = j <;>
      simp [reduce,x,a,b,n,Ne.symm n]
  have t := mn x (by rw [e]; exact g) (by
    rw [e]; intro z; simpa [Pi.single_apply,n] using congrFun z i)
  have v : lengthSq x = 2 := by
    unfold lengthSq
    rw [← sum_subset (subset_univ {i,j}) (by
      intro k _ h
      simp only [mem_insert,mem_singleton,not_or] at h
      simp [x,h.1,h.2]),sum_pair n]
    norm_num [x,Pi.single_apply,n,Ne.symm n]
  omega

theorem noPairs (mn : minimumAt F B 3) : pairs F (label F B) = 0 := by
  unfold pairs
  apply sum_eq_zero
  intro a _
  have l : (F.p.filter fun i => label F B i = a).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨u,v⟩ := mem_filter.mp hi
    obtain ⟨s,t⟩ := mem_filter.mp hj
    exact congrArg Subtype.val (unique F B mn ⟨i,u⟩ ⟨j,s⟩ (v.trans t.symm))
  omega

theorem binaryOneStep (h : coordinates F N b) (sub : N ≤ ambient F B)
    (mn : minimumAt F B 3) :
    Nat.card B ≤ N.relIndex (ambient F B) ∧
    (Nat.card B = N.relIndex (ambient F B) ↔ split F 4) := by
  have ck := checks F N b (label F B) B h sub (exponent F B) (nonzero F B mn) (parity F B)
  have l := (binaryBound F (label F B) ck).1
  have g := iffOptimal F (label F B) ck
  rw [optimum,noPairs F B mn,pow_zero,div_one] at l g
  rw [unitScale F N b B h sub le_rfl,unitEq F N b B h sub le_rfl]
  norm_num
  refine ⟨l,?_⟩
  rw [eq_comm,g,pattern,noPairs F B mn,mul_zero,card_eq_zero]
  constructor
  · rintro ⟨⟨t,r⟩,v⟩
    refine ⟨v,fun i => ?_⟩
    rcases r i with z|⟨u,e|e⟩
    · exact Or.inl z
    · have w : i ∈ edges F := mem_filter.mpr ⟨mem_univ _,u,e⟩
      rw [t] at w
      exact (notMem_empty _ w).elim
    exact Or.inr ⟨u,e⟩
  rintro ⟨v,r⟩
  refine ⟨⟨?_,fun i => (r i).imp_right (fun e => ⟨e.1,Or.inr e.2⟩)⟩,v⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have w := Edges.info F hi
  rcases r i with z|⟨_,e⟩ <;> linarith [w.1,w.2.1]
end CodeLattices.Moduli
