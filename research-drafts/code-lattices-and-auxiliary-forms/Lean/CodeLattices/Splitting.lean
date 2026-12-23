module

public import CodeLattices.Distribution
public import CodeLattices.Construction

@[expose] public section
noncomputable section
namespace CodeLattices.Splitting
open Matrix Finset Real Distribution Minors
variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Frame ι)

theorem zeroColumn (M : Matrix ι ι ℝ) (ps : (diagonal F.c * M).PosSemidef)
    (i : ι) (z : M i i = 0) : ∀ j, M j i = 0 := by
  have h : (diagonal F.c * M) *ᵥ Pi.single i 1 = 0 := by
    apply ps.dotProduct_mulVec_zero_iff.mp
    simp [dotProduct, Pi.single_apply, z, Matrix.col]
  rw [mulVec_single_one] at h
  intro j
  have e : (diagonal F.c * M) j i = 0 := congrFun h j
  rw [diagonal_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (F.pos j).ne'

theorem inactive (i : ι) (z : q F i = 0) : ∀ j ∈ F.p, F.A j i = 0 := by
  intro j hj
  have e := congrArg (fun M : Matrix ι ι ℝ => M j i) (projection F)
  rw [maskL,ite_eq_left hj,Matrix.mul_apply] at e
  simpa [zeroColumn F _ (gramPos F) i z] using e.symm

theorem pure (i : ι) (z : q F i = 1) : ∀ j ∉ F.p, F.A j i = 0 := by
  have g := zeroColumn F _ (otherPos F) i (by simp [← z,q])
  intro j hj
  have e : (F.A * (1-kernel F)) j i = 0 := by simp [Matrix.mul_apply,g]
  rw [Matrix.mul_sub,Matrix.mul_one,projection,Matrix.sub_apply,maskL,ite_eq_right hj,sub_zero] at e
  exact e

def splitAt (B : ℝ) := ∀ i, (∀ j ∈ F.p, F.A j i = 0) ∨
    ((∀ j ∉ F.p, F.A j i = 0) ∧ ∑ j ∈ F.p, F.A j i ^ 2 = B)

theorem noShort {B : ℝ} (hb : 4 ≤ B) (h : ∀ i, 0 < q F i → B ≤ F.c i) :
    1 ≤ cost F B ∧ (cost F B ≤ 1 → splitAt F B) := by
  have b : 0 < B := by linarith
  have nn (i : ι) (_ : i ∈ univ) : 0 ≤ Distance.rate B (q F i) (F.c i) := by
    rcases (rangeQ F i).1.eq_or_lt with z|p
    · simp [Distance.rate,← z]
    exact (Distance.kept hb p (rangeQ F i).2 (h i p)).1
  have e := complementaryPrice F b
  have cp : 0 < cost F B := div_pos (sq_pos_of_ne_zero (nonsingular F)) (pow_pos b _)
  constructor
  · by_contra! lt
    exact (log_neg cp lt).not_ge ((sum_nonneg nn).trans e)
  intro hc i
  rcases (rangeQ F i).1.eq_or_lt with z|p
  · exact Or.inl (inactive F i z.symm)
  have eq := le_antisymm ((single_le_sum nn (mem_univ i)).trans
    (e.trans (log_nonpos cp.le hc))) (nn i (mem_univ i))
  obtain ⟨u,v⟩ := (Distance.kept hb p (rangeQ F i).2 (h i p)).2 eq
  exact Or.inr ⟨pure F i u, by rw [← Distribution.length,u,v,one_mul]⟩

theorem fullMinimum {B : ℝ} (hb : 4 ≤ B)
    (h : ∀ i, (∑ j ∈ F.p, F.A j i ^ 2) ≠ 0 → B ≤ ∑ j ∈ F.p, F.A j i ^ 2) :
    B ^ F.p.card ≤ F.A.det ^ 2 ∧ (F.A.det ^ 2 ≤ B ^ F.p.card → splitAt F B) := by
  have b : 0 < B := by linarith
  have a := noShort F hb (by
    intro i p
    have e := Distribution.length F i
    exact (h i (e ▸ (mul_pos p (F.pos i)).ne' : (∑ j ∈ F.p, F.A j i ^ 2) ≠ 0)).trans
      (e ▸ mul_le_of_le_one_left (F.pos i).le (rangeQ F i).2))
  exact ⟨(one_le_div (pow_pos b _)).mp a.1,fun k => a.2 ((div_le_one (pow_pos b _)).mpr k)⟩
end CodeLattices.Splitting
