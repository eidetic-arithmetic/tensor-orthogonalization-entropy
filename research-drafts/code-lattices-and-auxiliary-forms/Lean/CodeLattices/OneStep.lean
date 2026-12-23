module

public import CodeLattices.Funding

@[expose] public section
noncomputable section
namespace CodeLattices.OneStep
open Finset Real Distribution Rounding RowTests Funding Geometry Index Module
variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Frame ι) (B : ℤ)

/-- A purely scalar inequality. The list is stored as a finite set with
natural multiplicities. Tests may choose the nearest integer at each point.
The zero coefficient for x below 1/12 is valid for every k up to six. -/
def Scalar (B : ℤ) := ∀ (I : Type) (s : Finset I) (x : I → ℝ) (n : I → ℕ) (a : ℝ),
  (∀ i ∈ s, 0 < x i ∧ x i < 1) → 0 ≤ a → a ≤ 1-1/((B:ℝ)-1) →
  (∃ l : ℤ, a + ∑ i ∈ s, n i*x i = l) →
  (∀ (k : ℤ) (m : I → ℤ), 1 ≤ k → k ≤ 6 → (∀ i ∈ s, x i < 1/12 → m i = 0) →
    1-(1+(k:ℝ)^2*a)/B ≤ ∑ i ∈ s, n i*energyAt k (x i) (m i)) →
  B*price B*a < ∑ i ∈ s, n i*x i*log (1/x i)

def vanishes (Z : ι → ι → ℤ) (j : ι) :=
    ∃ (k : ℤ) (m : ι → ℤ), 1 ≤ k ∧ k ≤ 6 ∧
      (∀ i ∈ longs F B, (B:ℝ)/F.c i < 1/12 → m i = 0) ∧
      ∀ l ∈ F.p, error F B j k (rounded F B j k m Z) l = 0

theorem nonzero (mn : minimum F B) (hb : 16 ≤ B) (cert : Scalar B)
    (Z : ι → ι → ℤ) (hz : ∀ i j, F.A i j = (Z i j:ℝ))
    (j : ι) (hj : j ∈ F.p) (h : ¬vanishes F B Z j) :
    price B*loss F B j < income F B j := by
  let n (i : ι) := (Z j i).natAbs^2
  have e (i : ι) : (n i:ℝ) = F.A j i ^ 2 := by
    rw [hz]; simp only [n,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs,sq_abs]
  have p : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have b : 4 ≤ B := by omega
  obtain ⟨l,u⟩ := rangeLoss F B b mn j hj
  have w := cert ι (longs F B) (fun i => (B:ℝ)/F.c i) n (loss F B j)
    (fun i hi => ⟨div_pos p (F.pos i),(div_lt_one (F.pos i)).mpr (mem_filter.mp hi).2⟩)
    l u (by simp_rw [e]; exact congruence F B j hj) (by
      intro k m hk g bound
      simp_rw [e]
      exact test F B b mn j hj k m Z hz (fun t => h ⟨k,m,hk,g,bound,t⟩))
  apply lt_of_mul_lt_mul_left _ p.le
  rw [← mul_assoc]
  apply w.trans_eq
  rw [income,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [e,one_div,inv_div]
  ring

theorem vanishing (mn : minimum F B) (hb : 16 ≤ B)
    (Z : ι → ι → ℤ) (hz : ∀ i j, F.A i j = (Z i j:ℝ))
    (S : Finset ι) (sub : S ⊆ F.p) (zero : ∀ j ∈ S, vanishes F B Z j) :
    ∑ j ∈ S, multi F B j ≤ (J F B).card := by
  have b : (16:ℝ) ≤ B := by exact_mod_cast hb
  have a (i : ι) (hi : i ∈ X F B) := (mem_filter.mp hi).1
  have c (i : ι) (hi : i ∈ X F B) := (mem_filter.mp (a i hi)).2.2
  have d : Disjoint (X F B) (J F B) := disjoint_left.mpr (fun i hi hj =>
    (c i hi).not_ge (mem_filter.mp hj).2.2.1)
  have u (i : ι) (hi : i ∈ X F B) (l : ι) (hl : l ∈ shorts F B) (n : i ≠ l) :
      dot F i l = 0 := by
    apply perpendicular _ _ _ n
    exact (mul_le_of_le_one_right
      (mul_nonneg (sub_nonneg.mpr (rangeQ F i).2) (F.pos i).le)
      (RowTests.norm F B mn l hl).2.2.le).trans_lt
      (RowTests.norm F B mn i (a i hi)).2.2
  apply Vanishing.shared F (X F B) S sub ((B:ℝ)-1) (by linarith) _ _ d
  · intro j hj
    obtain ⟨k,m,lo,_,cut,z⟩ := zero j hj
    refine ⟨k,rounded F B j k m Z,by omega,?_,?_,by simpa using z⟩
    · intro i hi
      simp [rounded,(c i hi).not_gt,hz,mul_comm]
    intro i hi l hl
    by_cases g : q F l = 0
    · simp [rounded,← hz,Splitting.inactive F l g j (sub hj)]
    have pl := lt_of_le_of_ne (rangeQ F l).1 (Ne.symm g)
    have n : i ≠ l := by rintro rfl; exact hl (mem_union_left _ hi)
    by_cases v : F.c l < B
    · rw [u i hi l (mem_filter.mpr ⟨mem_univ _,pl,v⟩) n,zero_mul]
    by_cases w : F.c l ≤ 12*B
    · by_contra bad
      have t := Vanishing.exception F i l (7/2) (by norm_num)
        (by norm_num; exact (mem_filter.mp hi).2) n (mul_ne_zero_iff.mp bad).1
      exact hl (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,pl,le_of_not_gt v,w,t⟩))
    have r : (B:ℝ) < F.c l := by linarith
    have l0 := cut l (mem_filter.mpr ⟨mem_univ _,r⟩) (by
      rw [div_lt_iff₀ (F.pos l)]; linarith)
    simp [rounded,r,l0]
  intro i hi j hj
  split
  · rename_i e; subst j; rw [self,(RowTests.norm F B mn i (a i hi)).1]
  exact u i hi j (a j hj) (by assumption)

theorem exclusion (mn : minimum F B) (hb : 16 ≤ B) (cert : Scalar B)
    (cheap : cost F B ≤ 1) : shorts F B = ∅ := by
  classical
  choose Z hz using F.intA
  let S := F.p.filter (vanishes F B Z)
  have sub : S ⊆ F.p := filter_subset _ _
  apply sufficient F B mn hb S sub (vanishing F B mn hb Z hz S sub
    (fun _ h => (mem_filter.mp h).2)) _ cheap
  intro j hj
  obtain ⟨a,b⟩ := mem_sdiff.mp hj
  exact nonzero F B mn hb cert Z hz j a (fun g => b (mem_filter.mpr ⟨a,g⟩))

/-- Reduction of the all-moduli assertion above three to Scalar.
In particular the index comparison needs no rank or projection data. -/
theorem modulus {m : ℕ} (hm : 4 ≤ m) (cert : Scalar ((m:ℤ)^2))
    (C : AddSubgroup (↥F.p → ZMod m)) (N : AddSubgroup (ι → ℤ)) (b : Basis ι ℤ N)
    (h : coordinates F N b) (sub : N ≤ ambient F C)
    (mn : Moduli.minimumAt F C ((m:ℤ)^2-1)) :
    Nat.card C ≤ N.relIndex (ambient F C) ∧
    (Nat.card C = N.relIndex (ambient F C) ↔ Moduli.split F ((m:ℝ)^2)) := by
  have lo : 2 ≤ m := by omega
  by_cases ns : ∀ i, 0 < q F i → (m:ℝ)^2 ≤ F.c i
  · exact Moduli.noShort F N b C h sub lo ns
  push Not at ns
  obtain ⟨i,hi,lt⟩ := ns
  have p : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have g : ((m:ℝ)^2)^F.p.card < F.A.det^2 := by
    by_contra! w
    have t : 16 ≤ (m:ℤ)^2 := by exact_mod_cast (show 16 ≤ m^2 by nlinarith)
    have u := tests F C N b h sub mn
    have e := exclusion F ((m:ℤ)^2) (by push_cast; exact u) t cert (by
      unfold cost; push_cast; exact (div_le_one (by positivity)).mpr w)
    have v : i ∈ shorts F ((m:ℤ)^2) := mem_filter.mpr ⟨mem_univ _,hi,by push_cast; exact lt⟩
    rw [e] at v
    exact notMem_empty _ v
  rw [Moduli.unitScale F N b C h sub lo,Moduli.unitEq F N b C h sub lo]
  exact ⟨g.le,fun e => (g.ne e).elim,fun s => (lt.not_ge
    ((s.2 i).resolve_left hi.ne').2.ge).elim⟩
end CodeLattices.OneStep
