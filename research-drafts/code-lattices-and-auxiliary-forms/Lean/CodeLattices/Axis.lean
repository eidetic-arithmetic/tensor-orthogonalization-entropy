module

public import CodeLattices.Distribution
public import CodeLattices.Character

@[expose] public section
noncomputable section
namespace CodeLattices.Axis
open Finset
variable {p : ℕ} [Fact p.Prime]

/-- The dual integral vector has range at least p, without a primitivity choice. -/
theorem spread (z u : Fin p → ℤ) (x : Fin p → ℝ) (s : ℝ) (ps : 0 < s)
    (nz : ((∑ j, z j : ℤ) : ZMod p) ≠ 0)
    (hx : ∀ i, (p:ℝ)*x i = p*(z i:ℝ) - ↑(∑ j, z j))
    (hu : ∀ i, (u i:ℝ) = s*x i) (i j : Fin p) (lt : x i < x j) :
    (p:ℝ) ≤ s*(x j - x i) := by
  have e : u i * ((p:ℤ)*z j - ∑ k, z k) = u j * ((p:ℤ)*z i - ∑ k, z k) := by
    suffices (u i:ℝ) * (p*(z j:ℝ) - ↑(∑ k, z k)) =
        (u j:ℝ) * (p*(z i:ℝ) - ↑(∑ k, z k)) by exact_mod_cast this
    rw [← hx,← hx,hu,hu]
    ring
  have g := congrArg (fun a : ℤ => (a : ZMod p)) e
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,ZMod.natCast_self,
    zero_mul,zero_sub] at g
  have d : (p:ℤ) ∣ u j - u i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub]
    exact sub_eq_zero.mpr (mul_right_cancel₀ (neg_ne_zero.mpr nz) g).symm
  have r : ((u j - u i : ℤ) : ℝ) = s*(x j-x i) := by rw [Int.cast_sub,hu,hu,mul_sub]
  have pos : (0:ℤ) < u j - u i := by
    have h : (0:ℝ) < ↑(u j - u i : ℤ) := by rw [r]; exact mul_pos ps (sub_pos.mpr lt)
    exact_mod_cast h
  rw [← r]
  exact_mod_cast Int.le_of_dvd pos d

omit [Fact p.Prime] in
theorem endpoints (x : Fin p → ℝ) (i j : Fin p) (lt : x i < x j) :
    (x j - x i)^2 ≤ 2 * ∑ k, x k ^ 2 := by
  have ne : i ≠ j := fun e => lt.ne (congrArg x e)
  have h := single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _)
    (mem_erase.mpr ⟨ne,mem_univ i⟩ : i ∈ univ.erase j)
  have e := sum_erase_add univ (fun k => x k ^ 2) (mem_univ j)
  nlinarith [sq_nonneg (x i + x j)]

theorem binaryVariance (x : Fin p → ℝ) (a : ℝ) (k : ℤ)
    (ha : (p:ℝ)*a = k) (neg : a < 0) (pos : 0 < a+1)
    (zero : ∑ i, x i = 0) (levels : ∀ i, x i = a ∨ x i = a+1) :
    (p:ℝ)-1 ≤ p * ∑ i, x i ^ 2 ∧
    (p * ∑ i, x i ^ 2 ≤ (p:ℝ)-1 → k = -1 ∨ k = 1-(p:ℤ)) := by
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e (i : Fin p) : x i ^ 2 = (2*a+1)*x i - a*(a+1) := by
    rcases levels i with h|h <;> rw [h] <;> ring
  have f : (p:ℝ)*∑ i, x i ^ 2 = -(k:ℝ)*(p+k) := by
    simp_rw [e]
    rw [sum_sub_distrib,← mul_sum,zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← ha]
    ring
  have t : k < 0 := by
    have h : (k:ℝ) < 0 := ha ▸ mul_neg_of_pos_of_neg pp neg
    exact_mod_cast h
  have l : 0 < (p:ℤ)+k := by
    have h : (0:ℝ) < p+k := by rw [← ha]; nlinarith [mul_pos pp pos]
    exact_mod_cast h
  rw [f]
  have h : (p:ℝ)-1 ≤ -(k:ℝ)*(p+k) := by
    have w : (p:ℤ)-1 ≤ -k*(p+k) := by
      nlinarith [mul_nonneg (show 0 ≤ -k-1 by omega) (show 0 ≤ (p:ℤ)+k-1 by omega)]
    exact_mod_cast w
  refine ⟨h, fun v => ?_⟩
  have r : -k*((p:ℤ)+k) ≤ (p:ℤ)-1 := by exact_mod_cast v
  by_contra! hn
  nlinarith [mul_pos (show 0 < -k-1 by omega) (show 0 < (p:ℤ)+k-1 by omega)]

/-- Below p, an exceptional column costs exactly p-1 and has no helper
component. The integral lift has two adjacent levels with one outlier. -/
theorem exceptional (z u : Fin p → ℤ) (x : Fin p → ℝ) (D : ℕ) (c : ℝ)
    (hd : 0 < D) (low : D < p) (pc : 0 < c) (norm : ∑ i, x i ^ 2 ≤ c)
    (nz : ((∑ j, z j : ℤ) : ZMod p) ≠ 0)
    (hx : ∀ i, (p:ℝ)*x i = p*(z i:ℝ) - ↑(∑ j, z j))
    (hu : ∀ i, (u i:ℝ) = (D:ℝ)/c*x i) :
    D = p-1 ∧ c = ∑ i, x i ^ 2 ∧
    (∀ i, p*x i = -1 ∨ p*x i = (p:ℝ)-1) ∨
    D = p-1 ∧ c = ∑ i, x i ^ 2 ∧
    (∀ i, p*x i = 1 ∨ p*x i = 1-(p:ℝ)) := by
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have zero : ∑ i, x i = 0 := by
    apply mul_left_cancel₀ pp.ne'
    rw [mul_zero,mul_sum]
    simp_rw [hx]
    rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Int.cast_sum,sub_self]
  have ne (i : Fin p) : x i ≠ 0 := by
    intro e
    have w := hx i
    rw [e,mul_zero] at w
    have g : (p:ℤ)*z i = ∑ j, z j := by exact_mod_cast sub_eq_zero.mp w.symm
    exact nz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨z i,g.symm⟩)
  obtain ⟨i,_,mi⟩ := exists_min_image univ x univ_nonempty
  obtain ⟨j,_,ma⟩ := exists_max_image univ x univ_nonempty
  have neg : x i < 0 := by
    by_contra! h
    exact zero.symm.not_lt (sum_pos (fun l hl => lt_of_le_of_ne
      (h.trans (mi l hl)) (ne l).symm) univ_nonempty)
  have pos : 0 < x j := by
    by_contra! h
    exact zero.not_lt (sum_neg (fun l hl => lt_of_le_of_ne
      ((ma l hl).trans h) (ne l)) univ_nonempty)
  let s := (D:ℝ)/c
  have ps : 0 < s := by unfold s; positivity
  have sc : s*c = D := div_mul_cancel₀ _ pc.ne'
  have low' : (D:ℝ) ≤ (p:ℝ)-1 := by
    have t : (D:ℝ)+1 ≤ p := by exact_mod_cast low
    linarith
  have e := spread z u x s ps nz hx hu i j (neg.trans pos)
  have small : x j - x i < 2 := by
    by_contra! h
    have l := endpoints x i j (neg.trans pos)
    have g : x j - x i ≤ c := by nlinarith
    linarith [mul_le_mul_of_nonneg_left g ps.le]
  have level (l : Fin p) : x l = x i ∨ x l = x i + 1 := by
    have g : x l - x i = ((z l - z i : ℤ) : ℝ) := by
      apply mul_left_cancel₀ pp.ne'
      rw [mul_sub,hx,hx,Int.cast_sub]; ring
    have a : (0:ℤ) ≤ z l-z i := by
      have w := sub_nonneg.mpr (mi l (mem_univ l))
      rw [g] at w
      exact_mod_cast w
    have b : z l-z i < 2 := by
      have w : x l - x i < 2 := by linarith [ma l (mem_univ l)]
      rw [g] at w
      exact_mod_cast w
    rcases (show z l-z i = 0 ∨ z l-z i = 1 by omega) with h|h <;>
      rw [h] at g <;> norm_num at g <;> first | left; linarith | right; linarith
  have v : x j = x i + 1 := (level j).resolve_left (neg.trans pos).ne'
  have sp : (p:ℝ) ≤ s := by rw [v] at e; linarith
  let k := (p:ℤ)*z i - ∑ j, z j
  have ki : (p:ℝ)*x i = k := by simp only [k,Int.cast_sub,Int.cast_mul,Int.cast_natCast,hx]
  obtain ⟨a,b⟩ := binaryVariance x (x i) k ki neg (v ▸ pos) zero level
  have t := mul_le_mul_of_nonneg_right sp (sum_nonneg (s := univ) fun l _ => sq_nonneg (x l))
  have h := mul_le_mul_of_nonneg_left norm ps.le
  have dc : D = p-1 := by
    have g : (D:ℝ)+1 = p := by linarith
    have f : D+1 = p := by exact_mod_cast g
    omega
  have ce : c = ∑ i, x i ^ 2 := mul_left_cancel₀ ps.ne' (by linarith)
  rcases b (by linarith) with g|g
  · left
    refine ⟨dc,ce,fun l => ?_⟩
    rw [g] at ki
    push_cast at ki
    rcases level l with w|w <;> rw [w] <;> first | left; linarith | right; linarith
  · right
    refine ⟨dc,ce,fun l => ?_⟩
    rw [g] at ki
    push_cast at ki
    rcases level l with w|w <;> rw [w] <;> first | left; linarith | right; linarith
end CodeLattices.Axis
