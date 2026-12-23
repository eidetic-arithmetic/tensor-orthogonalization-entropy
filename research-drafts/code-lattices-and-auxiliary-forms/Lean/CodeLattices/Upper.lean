module

public import CodeLattices.Tree

@[expose] public section
noncomputable section
namespace CodeLattices.Upper
open Matrix Finset Paley DualIndex Coordinates CodeLattices.Tree
open Classical
variable {p D : ℕ} [Fact p.Prime]
def u (o : Fin p) (a : Fin p) : ℤ := if a=o then 0 else 1

omit [Fact p.Prime] in
theorem assemble (hp : 1 < p) (block : Block (p-1) D) :
    ∃ (o t : Fin p) (R : Matrix (Fin p) (Fin p) ℤ),
      R.det.natAbs = D ∧ (∀ i j, i ≠ j → (Rᵀ*R) i j = 0) ∧
      ∀ i, i ≠ t → (u o ᵥ* R) i = 0 := by
  obtain ⟨I,J,ii,jj,pi,pj,x,w,z,g,d⟩ := block
  let e : Fin p ≃ Option I := (Fintype.equivFinOfCardEq
    (show Fintype.card (Option I) = p by rw [Fintype.card_option]; omega)).symm
  let f : Fin p ≃ Option (Option J) := (Fintype.equivFinOfCardEq
    (show Fintype.card (Option (Option J)) = p by rw [Fintype.card_option,Fintype.card_option]
                                                  omega)).symm
  let X : Option I → Option (Option J) → ℤ
    | none,none => 1
    | none,some _ | some _,none => 0
    | some _,some none => 1
    | some k,some (some j) => x j k
  let W : Option (Option J) → ℤ
    | none => 1
    | some none => p-1
    | some (some j) => w j
  let R : Matrix (Fin p) (Fin p) ℤ := Matrix.of fun k j => X (e k) (f j)
  have gram : Rᵀ * R = diagonal (fun j => W (f j)) := by
    ext i j
    rw [Matrix.mul_apply,diagonal_apply]
    simp only [transpose_apply,R,of_apply]
    rw [e.sum_comp (fun k => X k (f i)*X k (f j))]
    have t : ∀ a b, ∑ k, X k a*X k b = if a=b then W a else 0 := by
      rintro (_|(_|i)) (_|(_|j)) <;>
        simp [Fintype.sum_option,X,W,g,z,pi,Nat.cast_sub hp.le]
    simpa only [Equiv.apply_eq_iff_eq] using t (f i) (f j)
  refine ⟨e.symm none,f.symm (some none),R,?_,fun i j n => by
    rw [gram,diagonal_apply_ne _ n],?_⟩
  · have t := congrArg Matrix.det gram
    rw [det_mul,det_transpose,← sq,det_diagonal,f.prod_comp W,Fintype.prod_option,
      Fintype.prod_option] at t
    simp only [W,one_mul] at t
    rw [Nat.cast_sub hp.le,Nat.cast_one] at d
    exact Int.natAbs_eq_iff.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp (t.trans d))
  intro i n
  let v (k : Option I) : ℤ := if k=none then 0 else 1
  have aux (k : Fin p) : u (e.symm none) k = v (e k) := by simp [u,v,Equiv.eq_symm_apply]
  simp only [vecMul,dotProduct,R,of_apply,aux]
  rw [e.sum_comp (fun k => v k*X k (f i))]
  rw [Ne,Equiv.eq_symm_apply] at n
  cases h : f i with
  | none => simp [Fintype.sum_option,v,X]
  | some a =>
    cases a with
    | none => contradiction
    | some j => simp [Fintype.sum_option,v,X,z]

variable (A : Matrix (Fin p) (Fin p) ℤ) (o : Fin p)

omit [Fact p.Prime] in
theorem gram (d : Design A) :
    (basis A o)ᵀ * basis A o = (p:ℤ) • (1 : Matrix (Fin p) (Fin p) ℤ) -
      vecMulVec (u o) (u o) := by
  ext i j
  rw [Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,vecMulVec_apply]
  by_cases h : i=o <;> by_cases k : j=o
  · simp [basis,u,h,k]
  · simp [basis,u,h,k,Ne.symm k,d.sums]
  · simp [basis,u,h,k,d.sums]
  simp [basis,u,h,k,d.cols,mul_ite]

theorem nonsingular (d : Design A) (s : ∀ k, ∑ a, A k a = 0) :
    (basis A o).det ≠ 0 := by
  have t (i : Fin p) : ∃ v, basis A o *ᵥ v = (p:ℤ) • Pi.single i (1:ℤ) := by
    change (p:ℤ) • Pi.single i (1:ℤ) ∈ lattice (basis A o)
    rw [span A o d s]
    apply Construction.axes_le
    exact (Construction.axes _).mpr ⟨Pi.single i 1,by intro k; simp⟩
  choose v hv using t
  let M : Matrix (Fin p) (Fin p) ℤ := Matrix.of fun i j => v j i
  have eq : basis A o * M = (p:ℤ) • (1 : Matrix (Fin p) (Fin p) ℤ) := by
    ext i j
    have v1 := congrFun (hv j) i
    rw [Matrix.smul_apply,Matrix.one_apply]
    simp only [Pi.smul_apply,Pi.single_apply] at v1
    exact v1
  have h := congrArg Matrix.det eq
  rw [det_mul,det_smul,det_one,mul_one] at h
  intro a
  rw [a,zero_mul] at h
  exact (pow_ne_zero _ (show (p:ℤ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)) h.symm

def realizes (e : Fin p ≃ ZMod p) (n : ℕ) := ∃ M : Matrix (Fin p) (Fin p) ℤ,
  M.det ≠ 0 ∧ (∀ i j, i ≠ j → (Mᵀ*M) i j = 0) ∧
  lattice M ≤ Construction.lattice (code (Q e e)) ∧
  (lattice M).relIndex (Construction.lattice (code (Q e e))) = n

theorem realize (hp : 5 ≤ p) (e : Fin p ≃ ZMod p) (pos : 0 < D)
    (block : Block (p-1) D) : realizes e D := by
  obtain ⟨a,t,R,r,g,u1⟩ := assemble (by omega : 1 < p) block
  let B := Q e e
  have d := design hp e e
  have s (k : Fin p) : ∑ j, B k j = 0 := by
    let f := e.trans (Equiv.subLeft (e k))
    exact (f.sum_comp (quadraticChar (ZMod p))).trans
      (quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega))
  let M := basis B a * R
  have n : R.det ≠ 0 := Int.natAbs_pos.mp (by rw [r]; exact pos)
  have h : M.det ≠ 0 := by rw [det_mul]; exact mul_ne_zero (nonsingular B a d s) n
  refine ⟨M,h,?_,?_,?_⟩
  · intro i j ne
    unfold M
    rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Rᵀ _ (basis B a),gram B a d,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      mul_vecMulVec,vecMulVec_mul,mulVec_transpose,Matrix.sub_apply,Matrix.smul_apply,g i j ne,
      smul_zero,vecMulVec_apply]
    by_cases l : i=t
    · subst i; rw [u1 j ne.symm,mul_zero,sub_zero]
    rw [u1 i l,zero_mul,sub_zero]
  · rw [← span B a d s]
    rintro _ ⟨v,rfl⟩
    exact ⟨R *ᵥ v,(mulVec_mulVec v (basis B a) R )⟩
  rw [← span B a d s,indexMul B a M R h rfl,determinant _ n,r]

theorem upper (hp : 5 ≤ p) (e : Fin p ≃ ZMod p) :
    ∃ n, realizes e n ∧ n ≤ 2^(p-2)*(p-1)^Nat.log 2 (p-1) := by
  obtain ⟨n,t,b,h⟩ := bounded (p-1) (by omega)
  exact ⟨n,realize hp e t b,h⟩

theorem exactPower (hp : 5 ≤ p) (e : Fin p ≃ ZMod p) (k : ℕ) (w : p-1 = 2^k) :
    realizes e (2^(p-2)) := by
  apply realize hp e (by positivity)
  rw [show p-2 = p-1-1 by omega,w]
  exact dyadic k
end CodeLattices.Upper
