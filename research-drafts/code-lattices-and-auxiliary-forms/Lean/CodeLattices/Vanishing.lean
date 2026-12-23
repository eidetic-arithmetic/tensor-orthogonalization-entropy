module

public import CodeLattices.RowTests
public import CodeLattices.Compression

@[expose] public section
noncomputable section
namespace CodeLattices.Vanishing
open Matrix Finset Distribution Geometry RowTests Rounding
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem traceRank (A : Matrix ι κ ℝ) (w : ℝ) (hw : 0 < w)
    (ps : (w • (1 : Matrix ι ι ℝ) - A*Aᵀ).PosSemidef) :
    (A*Aᵀ).trace ≤ w*A.rank := by
  classical
  let M := A*Aᵀ
  have h : M.IsHermitian := by unfold M; simp [Matrix.IsHermitian]
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  have e : M = U * diagonal h.eigenvalues * Uᵀ := by
    have t := h.spectral_theorem
    simpa [U,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using t
  have g : Uᵀ * U = 1 := by
    have t := Unitary.coe_star_mul_self h.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using t
  have d : (w • (1 : Matrix ι ι ℝ) - diagonal h.eigenvalues).PosSemidef := by
    have t := ps.conjTranspose_mul_mul_same (U : Matrix ι ι ℝ)
    change (_ * (w • (1 : Matrix ι ι ℝ) - M) * _).PosSemidef at t
    rw [e] at t
    simp only [conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.mul_assoc,g] at t
    simpa only [← Matrix.mul_assoc,g,Matrix.one_mul] using t
  have b (i : ι) : h.eigenvalues i ≤ w := by
    have v : 0 ≤ (w • (1 : Matrix ι ι ℝ) - diagonal h.eigenvalues) i i := d.diag_nonneg
    simpa using v
  have k : M.trace ≤ w*M.rank := by
    rw [h.trace_eq_sum_eigenvalues,h.rank_eq_card_non_zero_eigs,Fintype.card_subtype,
      ← sum_boole, mul_sum]
    apply sum_le_sum
    intro i _
    by_cases z : h.eigenvalues i = 0
    · simp [z]
    simpa [z] using b i
  exact k.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast rank_mul_le_left A Aᵀ) hw.le)

variable (F : Frame ι) (X S : Finset ι)

def block : Matrix ↥X ↥S ℝ := Matrix.of fun i k => F.A k i

theorem charge (sub : S ⊆ F.p) (w : ℝ) (hw : 0 < w)
    (orth : ∀ i ∈ X, ∀ j ∈ X, dot F i j = if i=j then w else 0) :
    (∑ j ∈ S, ∑ i ∈ X, F.A j i ^ 2/F.c i) ≤ (block F X S).rank := by
  let A := block F X S
  let R := block F X (F.p \ S)
  have eq : w • (1 : Matrix ↥X ↥X ℝ) - A*Aᵀ = R*Rᵀ := by
    rw [sub_eq_iff_eq_add]
    ext i j
    rw [Matrix.smul_apply,Matrix.one_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
    have h := sum_sdiff sub (f := fun k => F.A k i*F.A k j)
    have v := orth _ i.property _ j.property
    unfold dot at v
    rw [v] at h
    rw [← sum_attach (F.p \ S),← sum_attach S] at h
    simpa [A,R,block,smul_eq_mul,mul_ite] using h.symm
  have t := traceRank A w hw (by rw [eq]; simpa using posSemidef_self_mul_conjTranspose R)
  have l (i : ι) (hi : i ∈ X) : w ≤ F.c i := by
    have v := orth i hi i hi
    rw [self,ite_eq_left rfl] at v
    exact v ▸ mul_le_of_le_one_left (F.pos i).le (rangeQ F i).2
  calc
    _ ≤ ∑ j ∈ S, ∑ i ∈ X, F.A j i ^ 2/w := sum_le_sum fun j _ =>
      sum_le_sum fun i hi => div_le_div_of_nonneg_left (sq_nonneg _) hw (l i hi)
    _ = (A*Aᵀ).trace/w := by
      rw [sum_comm]
      simp only [← sum_div]
      simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,A,block,of_apply,sq]
      simp_rw [← sum_attach X,← sum_attach S]
      rfl
    _ ≤ _ := (div_le_iff₀ hw).mpr (by rw [mul_comm]; exact t)

/-- S may contain zeros from different tests. The common exceptional set
J pays once for all vanishing rows. Coefficients on X are the test integer. -/
theorem shared (sub : S ⊆ F.p) (w : ℝ) (hw : 0 < w)
    (orth : ∀ i ∈ X, ∀ j ∈ X, dot F i j = if i=j then w else 0)
    (J : Finset ι) (dis : Disjoint X J)
    (tests : ∀ j ∈ S, ∃ (k : ℤ) (m : ι → ℤ), k ≠ 0 ∧
      (∀ i ∈ X, (m i:ℝ) = k*F.A j i) ∧
      (∀ i ∈ X, ∀ l ∉ X ∪ J, dot F i l * m l = 0) ∧
      ∀ l ∈ F.p, error F (w+1) j k m l = 0) :
    ∑ j ∈ S, ∑ i ∈ X, F.A j i ^ 2 / F.c i ≤ J.card := by
  apply (charge F X S sub w hw orth).trans
  let D : Matrix ↥X ↥J ℝ := Matrix.of fun i l => dot F i l
  suffices (block F X S).rank ≤ Fintype.card ↥J by
    rw [Fintype.card_coe] at this
    exact_mod_cast this
  apply Compression.sharedRank _ D
  intro j
  obtain ⟨k,m,n,t,out,z⟩ := tests j j.property
  refine ⟨k,fun l => m l,by exact_mod_cast n,fun i => ?_⟩
  have h : ∑ l, dot F i l*m l = F.A j i*(k*(w+1)) := by
    unfold dot
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    have e (a : ι) (ha : a ∈ F.p) : ∑ l,
        F.A a i*(F.A a l*m l) = F.A a i*(if a=j.val then k*(w+1) else 0) := by
      have b := z a ha
      unfold error at b
      simp only [← mul_sum,(sub_eq_zero.mp b).symm]
    rw [sum_congr rfl e]
    simp [mul_ite,sub j.property]
  rw [← sum_subset (subset_univ (X ∪ J)) (fun l _ hl => out i i.property l hl),
    sum_union dis,sum_congr rfl (fun l hl => congrArg (fun a : ℝ => a*m l)
      (orth i i.property l hl))] at h
  simp only [ite_mul,zero_mul,sum_ite_eq,ite_eq_left i.property,t i i.property] at h
  rw [← sum_attach J] at h
  change (k:ℝ)*F.A j i = ∑ l ∈ J.attach, dot F i l*m l
  linarith

theorem exception (i l : ι) (b : ℝ) (hb : 0 < b)
    (s : (1-q F i)*F.c i < 1/b) (n : i ≠ l) (ne : dot F i l ≠ 0) :
    b < (1-q F l)*F.c l := by
  by_contra! h
  apply ne
  apply perpendicular _ _ _ n
  exact (mul_le_mul_of_nonneg_left h
    (mul_nonneg (sub_nonneg.mpr (rangeQ F i).2) (F.pos i).le)).trans_lt
    ((lt_div_iff₀ hb).mp s)
end CodeLattices.Vanishing
