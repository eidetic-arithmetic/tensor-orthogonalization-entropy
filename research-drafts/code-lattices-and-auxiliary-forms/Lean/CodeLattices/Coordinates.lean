module

public import CodeLattices.Completion

@[expose] public section
noncomputable section
namespace CodeLattices.Coordinates
open Matrix Finset Paley DualIndex
variable {p : ℕ} [Fact p.Prime] (A : Matrix (Fin p) (Fin p) ℤ) (o : Fin p)
def basis : Matrix (Fin p) (Fin p) ℤ := Matrix.of fun k a => if a=o then 1 else A k a

omit [Fact p.Prime] in
theorem action (v : Fin p → ℤ) (k : Fin p) :
    (basis A o *ᵥ v) k = v o + ∑ a, A k a*(if a=o then 0 else v a) := by
  have e (a : Fin p) : basis A o k a*v a =
      (if a=o then v o else 0)+A k a*(if a=o then 0 else v a) := by
    by_cases h : a=o <;> simp [basis,h]
  simp only [mulVec,dotProduct,e,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

omit [Fact p.Prime] in
theorem coord (s : ∀ k, ∑ a, A k a = 0) (b : ℤ) (z : Fin p → ℤ) (k : Fin p) :
    (basis A o *ᵥ fun a => if a=o then b else z a-z o) k =
      b + ∑ a, A k a*z a := by
  rw [action,ite_eq_left rfl]
  have e (a : Fin p) : (if a=o then (0:ℤ) else if a=o then b else z a-z o) = z a-z o := by
    by_cases h : a=o <;> simp [h]
  simp only [e,mul_sub,sum_sub_distrib,← sum_mul,s,zero_mul,sub_zero]

theorem span (d : Design A) (s : ∀ k, ∑ a, A k a = 0) :
    lattice (basis A o) = Construction.lattice (code A) := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨v o,fun a => if a=o then 0 else v a,fun k => ?_⟩
    change (((basis A o *ᵥ v) k:ℤ):ZMod p) = _
    rw [action]
  intro h
  obtain ⟨b,z,hz⟩ := represent A d x h
  refine ⟨fun a => if a=o then b else z a-z o,?_⟩
  exact funext fun k => (coord A o s b z k).trans (hz k).symm

omit [Fact p.Prime] in
theorem indexMul (M R : Matrix (Fin p) (Fin p) ℤ) (h : M.det ≠ 0)
    (t : M = basis A o * R) :
    (lattice M).relIndex (lattice (basis A o)) = (lattice R).index := by
  have sub : lattice M ≤ lattice (basis A o) := by
    rintro _ ⟨v,rfl⟩
    exact ⟨R *ᵥ v,by simp [toLin'_apply,mulVec_mulVec,← t]⟩
  have n := h
  rw [t,det_mul] at n
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp n
  have g := AddSubgroup.relIndex_mul_index sub
  rw [determinant _ a,determinant _ h,t,det_mul,Int.natAbs_mul,mul_comm _ R.det.natAbs] at g
  rw [← t] at g
  rw [determinant _ b]
  exact Nat.eq_of_mul_eq_mul_right (Int.natAbs_pos.mpr a) g

omit [Fact p.Prime] in
theorem parseval (M : Matrix (Fin p) (Fin p) ℝ) (c : Fin p → ℝ)
    (pos : ∀ i, 0 < c i) (gram : Mᵀ*M = diagonal c) (v : Fin p → ℝ) :
    ∑ i, (∑ k, M k i*v k)^2/c i = ∑ k, v k ^ 2 := by
  let R := diagonal fun i => (c i)⁻¹
  have e : M * (R * Mᵀ) = 1 := by
    apply mul_eq_one_comm.mp
    rw [Matrix.mul_assoc,gram,diagonal_mul_diagonal]
    simp [fun i => (pos i).ne',diagonal_one]
  have h : M *ᵥ (R *ᵥ (Mᵀ *ᵥ v)) = v := by
    rw [mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,e,one_mulVec]
  calc
    _ = ∑ k, v k*(M *ᵥ (R *ᵥ (Mᵀ *ᵥ v))) k := by
      conv_rhs => arg 2; ext k; rw [show (M *ᵥ (R *ᵥ (Mᵀ *ᵥ v))) k =
        ∑ i, M k i*((c i)⁻¹*(∑ l, M l i*v l)) by
          simp only [mulVec,dotProduct,R,diagonal_apply,ite_mul,zero_mul,sum_ite_eq,
            mem_univ,ite_true,transpose_apply]]
      conv_rhs => arg 2; ext k; rw [mul_sum]
      rw [sum_comm (f := fun k i => v k*(M k i*((c i)⁻¹*(∑ l, M l i*v l))))]
      apply sum_congr rfl
      intro i _
      rw [sq, sum_mul,sum_div]
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by simp only [h,sq]

theorem ordinaryLower (hp : 5 ≤ p) (e : Fin p ≃ ZMod p)
    (M : Matrix (Fin p) (Fin p) ℤ) (h : M.det ≠ 0)
    (sub : lattice M ≤ Construction.lattice (code (Q e e)))
    (c : Fin p → ℝ) (pc : ∀ i, 0 < c i)
    (orth : ∀ i j, ∑ k, (M k i:ℝ)*M k j = if i=j then c i else 0) :
    2^(p-2) ≤ (lattice M).relIndex (Construction.lattice (code (Q e e))) := by
  let A := Q e e
  have d : Design A := design hp e e
  have s (k : Fin p) : ∑ a, A k a = 0 := by
    let g := e.trans (Equiv.subLeft (e k))
    exact (g.sum_comp (quadraticChar (ZMod p))).trans
      (quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega))
  have col (i : Fin p) : M.col i ∈ Construction.lattice (code A) :=
    sub ⟨Pi.single i 1,mulVec_single_one M i⟩
  choose b z hz using fun i => represent A d (M.col i) (col i)
  have w (i k : Fin p) : M k i = b i + ∑ a, A k a*z i a := hz i k
  have dot (i a : Fin p) : ∑ k, (M k i:ℝ)*A k a = p*(z i a:ℝ) - ↑(∑ j, z i j) := by
    exact_mod_cast coefficients A d (fun k => M k i) _ _ (w i) a
  have total (i : Fin p) : ∑ k, (M k i:ℝ) = p*(b i:ℝ) := by
    suffices ∑ k, M k i = p*b i by exact_mod_cast this
    simp_rw [w i,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [sum_comm]
    simp only [← sum_mul,d.sums,zero_mul,sum_const_zero,add_zero]
  let x (i a : Fin p) := (∑ k, (M k i:ℝ)*A k a)/p
  have pp : (0:ℝ)<p := by positivity
  have center (i a : Fin p) : p*x i a = p*(z i a:ℝ) - ↑(∑ j, z i j) := by
    unfold x; rw [mul_div_cancel₀ _ pp.ne',dot]
  have zero (i : Fin p) : ∑ a, x i a = 0 := by
    apply mul_left_cancel₀ pp.ne'
    rw [mul_zero,mul_sum]
    simp_rw [center]
    rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Int.cast_sum,sub_self]
  have ort (i j : Fin p) : ∑ a, x i a*x j a =
      (if i=j then c i/p else 0) - b i*b j := by
    have g (k : Fin p) : (M k j:ℝ) = b j + ∑ a, (A k a:ℝ)*z j a := by exact_mod_cast w j k
    have t : ∑ k, (M k i:ℝ)*M k j = p*(b i:ℝ)*b j + (p:ℝ)*∑ a, x i a*x j a := by
      conv_lhs => arg 2; ext k; rw [g k,mul_add,mul_sum]
      rw [sum_add_distrib,← sum_mul,total,sum_comm,mul_sum]
      congr 1
      simp_rw [← mul_assoc,← sum_mul]
      have f (a : Fin p) : (p:ℝ)*x i a*x j a =
          (∑ k, (M k i:ℝ)*A k a)*z j a - x i a*(↑(∑ l, z j l):ℝ) := by
        rw [dot,← center,mul_assoc]
        linear_combination x i a * center j a
      simp_rw [f,sum_sub_distrib,← sum_mul,zero,zero_mul,sub_zero]
    rw [orth] at t
    apply mul_left_cancel₀ pp.ne'
    rw [mul_sub]
    split at t <;> rename_i v
    · rw [ite_eq_left v,mul_div_cancel₀ _ pp.ne']; linarith
    rw [ite_eq_right v]; linarith
  let R : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun k i => M k i
  have gram : Rᵀ * R = diagonal c := by
    ext i j
    rw [Matrix.mul_apply,diagonal_apply]
    exact orth i j
  have rows (a : Fin p) : ∑ i, x i a ^ 2 / (c i/p) = 1-1/(p:ℝ) := by
    have t := parseval R c pc gram (fun k => A k a)
    have r : ∑ k, (A k a:ℝ)^2 = p-1 := by
      have g := d.cols a a
      simp only [ite_true,← sq] at g
      exact_mod_cast g
    rw [r] at t
    have u (i : Fin p) : x i a ^ 2 / (c i/p) = ((∑ k, R k i*A k a)^2/c i)/p := by
      have := pc i
      simp only [x,R,of_apply]
      field_simp
    rw [sum_congr rfl (fun i _ => u i),← sum_div,t,sub_div,div_self pp.ne']
  have last : ∑ i, (b i:ℝ)^2 / (c i/p) = 1 := by
    have t := parseval R c pc gram (fun _ => 1)
    simp only [R,of_apply,mul_one,total,one_pow,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul] at t
    have u (i : Fin p) : (b i:ℝ)^2/(c i/p) = (((p:ℝ)*b i)^2/c i)/p := by
      have := pc i
      field_simp
    rw [sum_congr rfl (fun i _ => u i),← sum_div,t,div_self pp.ne']
  let T : Ordinary.Frame p := ⟨z,b,x,fun i => c i/p,center,fun i => div_pos (pc i) pp,
    ort,rows,last⟩
  let j : Fin p := ⟨0,by omega⟩
  have eq : M = basis A j * W T j := by
    ext k i
    rw [Matrix.mul_apply]
    exact (w i k).trans (coord A j s (b i) (z i) k).symm
  change _ ≤ (lattice M).relIndex (Construction.lattice (code A))
  rw [← span A j d s,indexMul A j M _ h eq]
  exact lower T j
end CodeLattices.Coordinates
