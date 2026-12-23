module

public import CodeLattices.Trace
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section
/-! Lemma 9.1. The kernel exclusions are stated as nonzero columns
and distinct columns up to sign. -/
namespace CodeLattices.Spectrum
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem traceBound (M : Matrix ι ι ℝ) (ps : M.PosSemidef)
    (integer : ∀ i j, ∃ z : ℤ, M i j = z)
    (nz : ∀ i, M.col i ≠ 0)
    (sep : ∀ i j, i ≠ j → M.col i ≠ M.col j ∧ M.col i ≠ -M.col j) :
    2 * (Fintype.card ι : ℝ) ≤ M.trace + ∑ j, min 1 (ps.1.eigenvalues j) := by
  let U : Matrix ι ι ℝ := ps.1.eigenvectorUnitary
  let d := ps.1.eigenvalues
  let x (i j : ι) := U i j * Real.sqrt (d j)
  have factor : M = U * diagonal d * Uᵀ := by
    have h := ps.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U,d, Matrix.star_eq_conjTranspose] using h
  have unit : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self ps.1.eigenvectorUnitary
    simpa [U,Matrix.star_eq_conjTranspose] using h
  have fac (i k : ι) : M i k = Trace.gram x i k := by
    conv => lhs; rw [factor,Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal,Matrix.transpose_apply]
    unfold x
    have h : (Real.sqrt (d j))^2 = d j := Real.sq_sqrt (ps.eigenvalues_nonneg j)
    linear_combination - U i j * U k j * h
  have norm (j : ι) : ∑ i, x i j ^ 2 = d j := by
    have h := congrArg (fun A : Matrix ι ι ℝ => A j j) unit
    simp only [Matrix.mul_apply,transpose_apply,one_apply_eq,← sq] at h
    simp only [x,mul_pow,Real.sq_sqrt (show 0 ≤ d j from ps.eigenvalues_nonneg j),
      ← sum_mul,h,one_mul]
  have xn (i : ι) : x i ≠ 0 := by
    intro h
    apply nz i
    funext k
    simp [col_apply,fac,Trace.gram,h]
  have xs (i j : ι) (ne : i ≠ j) : x i ≠ x j ∧ x i ≠ -x j := by
    constructor
    · intro h
      apply (sep i j ne).1
      funext k
      simp [col_apply,fac,Trace.gram,h]
    · intro h
      apply (sep i j ne).2
      funext k
      simp [col_apply,fac,Trace.gram,h]
  choose Z eq using integer
  have h := Trace.integralTrace x Z (fun i j => (eq i j).symm.trans (fac i j)) xn xs
  simp_rw [← eq,norm] at h
  exact h
end CodeLattices.Spectrum
