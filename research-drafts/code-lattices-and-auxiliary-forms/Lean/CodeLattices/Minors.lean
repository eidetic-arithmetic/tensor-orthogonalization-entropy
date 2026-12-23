module

public import CodeLattices.Spectrum
public import Mathlib.Algebra.Order.Star.Real
public import CodeLattices.Price

@[expose] public section

/-! Principal minors and the distribution of projected bases. All minors
are padded by the identity, so zero-dimensional blocks need no convention. -/
noncomputable section
namespace CodeLattices.Minors
open Matrix Finset Real
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem unitDiagonal {A : Matrix ι ι ℝ} (ps : A.PosSemidef)
    (unit : ∀ i, A i i = 1) : A.det ≤ 1 := by
  by_cases z : A.det = 0
  · simp [z]
  have pd := ps.posDef_iff_isUnit.mpr ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr z))
  have d : A.det = ∏ i, ps.1.eigenvalues i := by simpa using ps.1.det_eq_prod_eigenvalues
  have t : (∑ i, ps.1.eigenvalues i) = ∑ _ : ι, (1:ℝ) := by
    simpa [Matrix.trace,unit] using ps.1.trace_eq_sum_eigenvalues.symm
  have pos (i : ι) : 0 < ps.1.eigenvalues i := pd.eigenvalues_pos i
  apply (log_nonpos_iff ps.det_nonneg).mp
  rw [d,Real.log_prod (fun i _ => (pos i).ne')]
  have l := sum_le_sum (s := univ) fun i _ => log_le_sub_one_of_pos (pos i)
  rwa [sum_sub_distrib,t,sub_self] at l

theorem hadamard {A : Matrix ι ι ℝ} (ps : A.PosSemidef) :
    A.det ≤ ∏ i, A i i := by
  by_cases z : A.det = 0
  · rw [z]
    exact prod_nonneg fun i _ => ps.diag_nonneg
  have pd := ps.posDef_iff_isUnit.mpr ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr z))
  let v := fun i => (Real.sqrt (A i i))⁻¹
  let D := diagonal v
  have tr : Dᴴ = D := by
    ext i j
    by_cases e : i = j
    · subst j; simp [D]
    · simp [D,e,Ne.symm e]
  have h := ps.conjTranspose_mul_mul_same D
  rw [tr] at h
  have e (i : ι) : v i * A i i * v i = 1 := by
    have p : 0 < A i i := pd.diag_pos
    have s := Real.sq_sqrt p.le
    have nz := (Real.sqrt_pos.mpr p).ne'
    unfold v
    field_simp
    exact s.symm
  have u := unitDiagonal h (by intro i; rw [Matrix.mul_diagonal,Matrix.diagonal_mul]; exact e i)
  rw [det_mul,det_mul] at u
  have p : 0 < ∏ i, A i i := prod_pos fun _ _ => pd.diag_pos
  have eq : D.det * (∏ i, A i i) * D.det = 1 := by
    unfold D
    rw [det_diagonal, ← prod_mul_distrib, ← prod_mul_distrib]
    simp_rw [e,prod_const_one]
  calc
    A.det = (D.det*A.det*D.det) * ∏ i, A i i := by
      linear_combination - A.det * eq
    _ ≤ _ := mul_le_of_le_one_left p.le u

def pick (s : Finset ι) (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if j ∈ s then A i j else B i j

def prob (K : Matrix ι ι ℝ) (s : Finset ι) : ℝ := (pick s K (1-K)).det

theorem expand (A B : Matrix ι ι ℝ) :
    (A+B).det = ∑ s : Finset ι, (pick s A B).det := by
  rw [← det_transpose, transpose_add]
  refine (Matrix.detRowAlternating.map_add_univ Aᵀ Bᵀ).trans ?_
  apply sum_congr rfl
  intro s _
  rw [← det_transpose]
  have eq : (pick s A B)ᵀ = Matrix.of (s.piecewise Aᵀ Bᵀ) := by
    ext i j
    by_cases h : i ∈ s <;> simp [pick,Finset.piecewise,h]
  rw [eq]
  rfl

theorem total (K : Matrix ι ι ℝ) : ∑ s, prob K s = 1 := by
  unfold prob
  rw [← expand,add_sub_cancel,det_one]

theorem forced (K : Matrix ι ι ℝ) (s : Finset ι) :
    (pick s K 1).det = ∑ t : Finset ι, if s ⊆ t then prob K t else 0 := by
  have eq : pick s K 1 = K + pick s 0 (1-K) := by
    ext i j; by_cases h : j ∈ s <;> simp [pick,h]
  rw [eq,expand]
  apply sum_congr rfl
  intro t _
  split
  · rename_i sub
    unfold prob
    congr 1
    ext i j
    by_cases h : j ∈ t
    · simp [pick,h]
    · have g : j ∉ s := fun a => h (sub a)
      simp [pick,h,g]
  · rename_i ns
    obtain ⟨i,h,g⟩ := not_subset.mp ns
    exact det_eq_zero_of_column_eq_zero i (by intro j; simp [pick,g,h])

theorem marginal (K : Matrix ι ι ℝ) (i : ι) :
    (∑ t : Finset ι, if i ∈ t then prob K t else 0) = K i i := by
  have e := forced K {i}
  simp only [singleton_subset_iff] at e
  rw [← e]
  have eq : pick {i} K 1 = (1 : Matrix ι ι ℝ).updateCol i
      (fun k => ∑ j, K j i • (1 : Matrix ι ι ℝ) k j) := by
    ext a b
    by_cases h : b = i
    · subst b; simp [pick,Matrix.one_apply]
    · simp [pick,h]
  rw [eq,det_updateCol_sum,det_one,smul_eq_mul,mul_one]

def mask (s : Finset ι) : Matrix ι ι ℝ := diagonal (fun i => if i ∈ s then 1 else 0)

def pad (s : Finset ι) (M : Matrix ι ι ℝ) := mask s * M * mask s + mask sᶜ

theorem maskL (s : Finset ι) (M : Matrix ι ι ℝ) (i j : ι) :
    (mask s * M) i j = if i ∈ s then M i j else 0 := by
  simp [mask,diagonal_mul,ite_mul]

theorem maskR (s : Finset ι) (M : Matrix ι ι ℝ) (i j : ι) :
    (M * mask s) i j = if j ∈ s then M i j else 0 := by
  simp [mask,mul_diagonal,mul_ite]

theorem maskSq (s : Finset ι) : mask s * mask s = mask s := by
  unfold mask
  rw [diagonal_mul_diagonal]
  congr 1
  funext i; split <;> simp

theorem maskAdd (s : Finset ι) : mask s + mask sᶜ = 1 := by
  ext i j
  by_cases e : i = j
  · subst j; by_cases h : i ∈ s <;> simp [mask,h]
  · simp [mask,e]

omit [Fintype ι] in
theorem maskT (s : Finset ι) : (mask s)ᵀ = mask s := by
  ext i j
  by_cases e : i = j
  · subst j; rfl
  · simp [mask,e,Ne.symm e]

theorem padDet (s : Finset ι) (M : Matrix ι ι ℝ) :
    (pad s M).det = (pick s M 1).det := by
  have a : pick s M 1 = 1 + (M-1) * mask s := by
    ext i j
    rw [Matrix.add_apply,maskR]
    by_cases h : j ∈ s <;> simp [pick,h]
  have b : pad s M = 1 + mask s * ((M-1)*mask s) := by
    unfold pad
    rw [Matrix.sub_mul, Matrix.one_mul,Matrix.mul_sub,maskSq,← Matrix.mul_assoc]
    conv => rhs; lhs; rw [← maskAdd s]
    abel
  rw [a,b,det_one_add_mul_comm, Matrix.mul_assoc,maskSq]

theorem padPos {M : Matrix ι ι ℝ} (h : M.PosSemidef) (s : Finset ι) :
    (pad s M).PosSemidef := by
  have e : (mask s)ᴴ = mask s := by simpa using maskT s
  have k := h.conjTranspose_mul_mul_same (mask s)
  rw [e] at k
  exact k.add (posSemidef_diagonal_iff.mpr (by intro i; split <;> simp))

theorem padScale (s : Finset ι) (K : Matrix ι ι ℝ) (c : ι → ℝ) :
    pad s (diagonal c * K) =
      diagonal (fun i => if i ∈ s then c i else 1) * pad s K := by
  ext i j
  by_cases a : i ∈ s <;> by_cases b : j ∈ s <;>
    simp only [pad,Matrix.add_apply,maskR,maskL,diagonal_mul] <;>
    simp [mask,diagonal_apply,a,b]

theorem scaled (s : Finset ι) (K : Matrix ι ι ℝ) (c : ι → ℝ) :
    (pad s (diagonal c * K)).det = (∏ i ∈ s, c i) * (pick s K 1).det := by
  rw [padScale,det_mul,padDet,det_diagonal,prod_ite_mem,univ_inter]

theorem bounds (s : Finset ι) (K : Matrix ι ι ℝ) (c : ι → ℝ)
    (pos : ∀ i, 0 < c i) (h : (diagonal c * K).PosSemidef) :
    0 ≤ (pick s K 1).det ∧ (pick s K 1).det ≤ ∏ i ∈ s, K i i := by
  have p := padPos h s
  have a := p.det_nonneg
  have b := hadamard p
  have d (i : ι) : pad s (diagonal c * K) i i =
      if i ∈ s then c i * K i i else 1 := by
    simp only [pad,Matrix.add_apply,maskR,maskL,diagonal_mul]
    by_cases hi : i ∈ s <;> simp [hi,mask]
  rw [scaled] at a b
  simp_rw [d] at b
  rw [prod_ite_mem,univ_inter,prod_mul_distrib] at b
  have pc := prod_pos (s := s) fun i _ => pos i
  exact ⟨nonneg_of_mul_nonneg_right a pc, le_of_mul_le_mul_left b pc⟩

theorem splitColumns (s : Finset ι) (A B : Matrix ι ι ℝ) :
    pick s A B = A * mask s + B * mask sᶜ := by
  ext i j
  rw [Matrix.add_apply,maskR,maskR]
  by_cases h : j ∈ s <;> simp [pick,h]

theorem complementary (s : Finset ι) (K : Matrix ι ι ℝ) :
    prob (1-K) sᶜ = prob K s := by
  unfold prob
  rw [splitColumns,splitColumns,compl_compl,sub_sub_cancel,add_comm]

theorem mixed (s p : Finset ι) {A K : Matrix ι ι ℝ} (h : A*K = mask p * A) :
    A * pick s K (1-K) = pick s (mask p * A) (mask pᶜ * A) := by
  have aux : A * (1-K) = mask pᶜ * A := by
    rw [Matrix.mul_sub,Matrix.mul_one,h,sub_eq_iff_eq_add,← Matrix.add_mul,add_comm,
      maskAdd,Matrix.one_mul]
  rw [splitColumns,splitColumns,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,h,aux]

theorem supportSize (p : Finset ι) {A K : Matrix ι ι ℝ} (ha : A.det ≠ 0)
    (h : A*K = mask p * A) (s : Finset ι) (nz : prob K s ≠ 0) :
    s.card = p.card := by
  have ne := mul_ne_zero ha nz
  unfold prob at ne
  rw [← det_mul,mixed s p h,det_apply'] at ne
  obtain ⟨σ,_,hσ⟩ := exists_ne_zero_of_sum_ne_zero ne
  have d := prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ)
  have pattern (i : ι) : i ∈ s ↔ σ i ∈ p := by
    have a := d i (mem_univ i)
    simp only [pick,of_apply,maskL,mem_compl] at a
    split_ifs at a <;> simp_all only [ne_eq,not_true_eq_false]
  have eq : s.map σ.toEmbedding = p := by
    ext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    simp [pattern]
  exact (card_map (f := σ.toEmbedding) (s := s)).symm.trans (congrArg card eq)

theorem exactMinor (K : Matrix ι ι ℝ) {n : ℕ}
    (support : ∀ s, prob K s ≠ 0 → s.card = n)
    (s : Finset ι) (nz : prob K s ≠ 0) :
    (pick s K 1).det = prob K s := by
  rw [forced, sum_eq_single_of_mem s (mem_univ s)]
  · simp
  intro t _ ne
  split
  · rename_i h
    by_contra nonzero
    exact ne (eq_of_subset_of_card_le h ((support t nonzero).trans
       (support s nz).symm).le).symm
  · rfl

theorem supportedBounds (p : Finset ι) {A K : Matrix ι ι ℝ} (ha : A.det ≠ 0)
    (h : A*K = mask p * A) (c : ι → ℝ) (pos : ∀ i, 0 < c i)
    (ps : (diagonal c * K).PosSemidef) (s : Finset ι) (nz : prob K s ≠ 0) :
    0 < prob K s ∧ prob K s ≤ ∏ i ∈ s, K i i := by
  have b := bounds s K c pos ps
  rw [exactMinor K (supportSize p ha h) s nz] at b
  exact ⟨lt_of_le_of_ne b.1 (Ne.symm nz),b.2⟩
end CodeLattices.Minors
