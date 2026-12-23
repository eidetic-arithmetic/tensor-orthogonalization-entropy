module

public import CodeLattices.Four

@[expose] public section
noncomputable section
namespace CodeLattices.High
open Finset Distribution Geometry Module Index Construction Rounding
variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Frame ι)

def avoids := ∀ (v : ι → ℤ),
  ∀ (j k : ι), j ∈ F.p → k ∈ F.p → j ≠ k → ∀ s : ℤ, s^2 = 1 →
  (∀ l ∈ F.p, ∑ i, F.A l i*v i = (8:ℝ)*((if l=j then 1 else 0)+if l=k then (s:ℝ) else 0)) → False

theorem avoid (C : AddSubgroup (↥F.p → ZMod 3)) (N : AddSubgroup (ι → ℤ))
    (b : Basis ι ℤ N) (h : coordinates F N b) (sub : N ≤ ambient F C)
    (mn : Moduli.minimumAt F C 8) : avoids F := by
  intro v j k hj hk ne s hs t
  let y (l : ↥F.p) : ℤ := (if l.val=j then 1 else 0)+if l.val=k then s else 0
  have mem : y ∈ lattice C := by
    let w := ∑ i, v i • (b i).val
    have a : w ∈ ambient F C := sub (N.sum_mem fun i _ => N.zsmul_mem (b i).property _)
    have z : (9:ℤ) • y ∈ lattice C := by
      apply axes_le
      apply (axes _).mpr
      exact ⟨(3:ℤ) • y,fun l => by simp; ring⟩
    have d : y = (9:ℤ) • y - fun l : ↥F.p => w l := by
      ext l
      have r := t l l.property
      unfold coordinates at h
      have r' : ∑ i, (b i).val l.val * v i = 8*y l := by
        unfold y

        simp only [h] at r
        exact_mod_cast r
      simp only [Pi.sub_apply,Pi.smul_apply,w,Finset.sum_apply]
      simp only [zsmul_eq_mul,Int.cast_id,mul_comm (v _)]
      rw [r']
      unfold y
      ring
    rw [d]
    exact (lattice C).sub_mem z a
  have z : y ≠ 0 := by
    intro he
    have g := congrFun he ⟨j,hj⟩
    simp [y,ne] at g
  have g := Construction.minimum C mn y mem z
  have r (l : ι) : ((if l=j then 1 else 0)+(if l=k then s else 0))^2 =
      (if l=j then 1 else (0:ℤ))+(if l=k then 1 else 0) := by
    by_cases a : l=j
    · subst l; simp [ne]
    by_cases b : l=k <;> simp [a,b,hs,ne.symm]
  unfold lengthSq at g
  simp only [y,r,sum_add_distrib] at g
  rw [← Finset.attach_eq_univ, sum_attach F.p (fun l => if l=j then (1:ℤ) else 0), sum_attach F.p (fun l => if l=k then (1:ℤ) else 0)] at g
  norm_num [hj,hk] at g

variable (X : Finset ι)
def rows := F.p.filter fun j => ∑ i ∈ X, F.A j i ^ 2 = 7
def cross (j k : ι) := ∑ i ∈ X, F.A j i * F.A k i
def d (j l : ι) := (if l=j then 8 else 0) - cross F X l j

theorem gram (orth : ∀ i ∈ X, ∀ k ∈ X, dot F i k = if i=k then 8 else 0)
    (j k : ι) (hj : j ∈ F.p) (hk : k ∈ F.p) :
    ∑ l ∈ F.p, d F X j l*d F X k l =
      (if j=k then 64 else 0) - 8*cross F X j k := by
  have t : ∑ l ∈ F.p, cross F X l j * cross F X l k = 8 * cross F X j k := by
    simp only [cross,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    have e (m : ι) (hm : m ∈ X) :
        ∑ l ∈ F.p, F.A l m*F.A j m*(F.A l i*F.A k i) =
          (if i=m then 8 else 0)*(F.A j m*F.A k i) := by
      rw [← orth i hi m hm,dot,sum_mul]
      apply sum_congr rfl
      intro l _
      ring
    rw [sum_congr rfl e]
    simp [ite_mul,hi]
  have sym : cross F X k j = cross F X j k := by simp [cross,mul_comm]
  simp only [d,sub_mul,mul_sub,sum_sub_distrib,t,ite_mul,mul_ite,zero_mul,mul_zero,
    sum_ite_eq',ite_eq_left hj,ite_eq_left hk,sym]
  by_cases h : j=k
  · subst k; simp; ring
  simp [h,Ne.symm h]; ring

theorem orthogonal (orth : ∀ i ∈ X, ∀ k ∈ X, dot F i k = if i=k then 8 else 0)
    (av : avoids F) (j : ι) (hj : j ∈ rows F X) (k : ι) (hk : k ∈ rows F X) :
    ∑ l ∈ F.p, d F X j l*d F X k l = if j=k then 8 else 0 := by
  obtain ⟨pj,rj⟩ := mem_filter.mp hj
  obtain ⟨pk,rk⟩ := mem_filter.mp hk
  have diag (m : ι) (pm : m ∈ F.p) (rm : ∑ i ∈ X, F.A m i ^ 2 = 7) :
      ∑ l ∈ F.p, d F X m l ^ 2 = 8 := by
    simp only [sq] at rm ⊢
    rw [gram F X orth m m pm pm,cross,rm]
    norm_num
  by_cases ne : j=k
  · subst k; simpa only [sq,ite_true] using diag j pj rj
  have g := gram F X orth j k pj pk
  rw [ite_eq_right ne] at g ⊢
  choose Z hz using F.intA
  have w : cross F X j k = (↑(∑ i ∈ X, Z j i*Z k i : ℤ):ℝ) := by
    simp [cross,hz]
  have bound (s : ℤ) (hs : s^2=1) : (s:ℝ)*cross F X j k < 1 := by
    have hs' : (s:ℝ)^2=1 := by exact_mod_cast hs
    let f (l : ι) := d F X j l + s*d F X k l
    have r : ∑ l ∈ F.p, f l ^ 2 = 16-16*s*cross F X j k := by
      have a (l : ι) : f l ^ 2 = d F X j l ^ 2 + d F X k l ^ 2 +
          2*s*(d F X j l*d F X k l) := by
        unfold f; rw [add_sq,mul_pow,hs']; ring
      simp_rw [a,sum_add_distrib,← mul_sum,g,diag j pj rj,diag k pk rk]
      ring
    by_contra! e
    have z := (sum_eq_zero_iff_of_nonneg (s := F.p) (fun l _ => sq_nonneg (f l))).mp
      (le_antisymm (by rw [r]; linarith) (sum_nonneg fun l _ => sq_nonneg (f l)))
    apply av (fun i => if i ∈ X then Z j i + s*Z k i else 0) j k pj pk ne s hs
    intro l hl
    have a := sq_eq_zero_iff.mp (z l hl)
    simp only [f,d,cross,hz] at a
    simp only [apply_ite ((↑) : ℤ → ℝ),Int.cast_zero,Int.cast_add,Int.cast_mul,
      mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,hz,mul_add,sum_add_distrib]
    simp_rw [mul_left_comm (Z l _:ℝ) (s:ℝ),← mul_sum]
    split_ifs at * <;> linarith
  have a := bound 1 (by decide)
  have b := bound (-1) (by decide)
  rw [w] at a b g
  norm_num only [Int.cast_one,Int.cast_neg,one_mul,neg_mul] at a b
  have t : (-1:ℝ) < (↑(∑ i ∈ X, Z j i*Z k i : ℤ):ℝ) := by linarith
  have u : (-1:ℤ) < ∑ i ∈ X, Z j i*Z k i := by exact_mod_cast t
  have v : ∑ i ∈ X, Z j i*Z k i < (1:ℤ) := by exact_mod_cast a
  rw [g,show (∑ i ∈ X, Z j i*Z k i : ℤ) = 0 by omega]
  norm_num

theorem bessel (orth : ∀ i ∈ X, ∀ k ∈ X, dot F i k = if i=k then 8 else 0)
    (av : avoids F) (i : ι) (perp : ∀ k ∈ X, dot F k i = 0) :
    8 * ∑ j ∈ rows F X, F.A j i ^ 2 ≤ ∑ j ∈ F.p, F.A j i ^ 2 := by
  let y (l : ι) := ∑ j ∈ rows F X, d F X j l*F.A j i
  have e : ∑ l ∈ F.p, y l ^ 2 = 8 * ∑ j ∈ rows F X, F.A j i ^ 2 := by
    simp only [y,sq,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [sum_comm]
    have r (k : ι) (hk : k ∈ rows F X) :
        ∑ l ∈ F.p, d F X k l*F.A k i*(d F X j l*F.A j i) =
          (if j=k then 8 else 0)*(F.A j i*F.A k i) := by
      rw [← orthogonal F X orth av j hj k hk,sum_mul]
      apply sum_congr rfl
      intro l _
      ring
    rw [sum_congr rfl r]
    simp [ite_mul,hj]
  have r : ∑ l ∈ F.p, y l*F.A l i = 8 * ∑ j ∈ rows F X, F.A j i ^ 2 := by
    simp only [y,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    have p := (mem_filter.mp hj).1
    simp only [d,sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',ite_eq_left p]
    have z : ∑ l ∈ F.p, cross F X l j*F.A j i*F.A l i = 0 := by
      simp only [cross,sum_mul]
      rw [sum_comm]
      apply sum_eq_zero
      intro k hk
      convert congrArg (fun x => x*F.A j k*F.A j i) (perp k hk) using 1
      · simp only [dot,sum_mul]
        apply sum_congr rfl
        intro l _
        ring
      ring
    rw [z]; ring
  have a := sum_nonneg (s := F.p) (fun l _ => sq_nonneg (y l-F.A l i))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib, mul_assoc,← mul_sum] at a
  linarith
end CodeLattices.High
