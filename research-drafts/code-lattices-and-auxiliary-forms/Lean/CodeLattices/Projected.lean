module

public import CodeLattices.Index
public import CodeLattices.Stabilization

@[expose] public section
noncomputable section
namespace CodeLattices.Projected
open Finset Matrix Distribution Index Module
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fact p.Prime] [DecidableEq ι] in
theorem contraction (x : ι → Fin p → ℝ) (c : ι → ℝ) (pc : ∀ i, 0 < c i)
    (gram : ∀ a b, ∑ i, x i a*x i b/c i = (if a=b then 1 else 0) - 1/(p:ℝ))
    (i : ι) : ∑ a, x i a ^ 2 ≤ c i := by
  let v (j : ι) := ∑ a, x i a*x j a
  have e : ∑ j, v j ^ 2/c j = ∑ a, x i a ^ 2 - (∑ a, x i a)^2/(p:ℝ) := by
    calc
      _ = ∑ a, ∑ b, x i a*x i b*(∑ j, x j a*x j b/c j) := by
        simp only [v,sq,sum_mul,mul_sum,sum_div]
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [gram,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
          sum_ite_eq,mem_univ,ite_true,← sum_mul,← mul_sum,sq]
        ring
  have h := single_le_sum (f := fun j => v j ^ 2/c j)
    (fun j _ => div_nonneg (sq_nonneg _) (pc j).le) (mem_univ i)
  rw [e] at h
  have t := h.trans (sub_le_self _ (by positivity))
  rw [div_le_iff₀ (pc i)] at t
  have w : v i = ∑ a, x i a ^ 2 := by simp [v,sq]
  rw [w] at t
  nlinarith [pc i]

variable (F : Frame ι)

theorem inverse :
    F.A * diagonal (fun i => (F.c i)⁻¹) * (F.Aᵀ * F.G) = 1 := by
  rw [Matrix.mul_assoc]
  apply mul_eq_one_comm.mp
  rw [Matrix.mul_assoc,F.orth,diagonal_mul_diagonal]
  simp [fun i => (F.pos i).ne',diagonal_one]

/-- The axis vectors are written in integer coordinates of the ambient
lattice L. The columns of the frame form an integer basis of N. -/
theorem helperBound (hp : 5 ≤ p) (L N : AddSubgroup (ι → ℤ)) (b : Basis ι ℤ N)
    (h : coordinates F N b) (sub : N ≤ L)
    (V : Matrix ι (Fin p) ℤ) (mem : ∀ a, V.col a ∈ L)
    (Y : Matrix ι (Fin p) ℝ) (cast : ∀ i a, Y i a = (V i a:ℝ))
    (fixed : F.G*Y = Y)
    (gram : ∀ a b, (Yᵀ*Y) a b = (if a=b then (p:ℝ) else 0)-1)
    (expansion : ∀ i, ∃ z : Fin p → ℤ, ∀ a,
      (F.Aᵀ*Y) i a = p*(z a:ℝ)-↑(∑ j, z j)) :
    p ≤ N.relIndex L := by
  let R := diagonal fun i => (F.c i)⁻¹
  let X := F.Aᵀ * Y
  let x (i : ι) (a : Fin p) := X i a / p
  let c (i : ι) := F.c i / p
  have pp : (0:ℝ)<p := by positivity
  have pc (i : ι) : 0 < c i := div_pos (F.pos i) pp
  have e : Xᵀ * R * X = Yᵀ * Y := by
    have a : F.A * R * (F.Aᵀ*Y) = Y := by
      have t := congrArg (fun M : Matrix ι ι ℝ => M * Y) (inverse F)
      rw [Matrix.mul_assoc,Matrix.mul_assoc F.Aᵀ,fixed,Matrix.one_mul] at t
      exact t
    unfold X
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc F.A,a]
  have parseval (a d : Fin p) : ∑ i, x i a*x i d/c i =
      (if a=d then 1 else 0)-1/(p:ℝ) := by
    calc
      _ = (Xᵀ * R * X) a d/p := by
        rw [Matrix.mul_apply,sum_div]
        apply sum_congr rfl
        intro i _
        rw [mul_diagonal,transpose_apply]
        unfold x c
        have := F.pos i
        field_simp
      _ = _ := by
        rw [e,gram,sub_div]
        split <;> simp [pp.ne']
  have hn : N.index ≠ 0 := by
    intro g
    have t := index F N b h
    rw [g,Nat.cast_zero,zero_pow (by decide)] at t
    exact (sq_pos_of_ne_zero (nonsingular F)).ne t
  have rn : N.relIndex L ≠ 0 := by
    intro g
    exact hn (by rw [← AddSubgroup.relIndex_mul_index sub,g,zero_mul])
  let Q := L ⧸ N.addSubgroupOf L
  let : Fintype Q := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero rn)
  let y (a : Fin p) : Q := QuotientAddGroup.mk' _ ⟨V.col a,mem a⟩
  choose z hz using expansion
  have pair (a d : Fin p) (k l : ℕ) (eq : k • y a = l • y d) (i : ι) :
      ∃ n : ℤ, k*x i a-l*x i d = n*c i := by
    let w : L := k • (⟨V.col a,mem a⟩ : L) - l • (⟨V.col d,mem d⟩ : L)
    have wm : w.val ∈ N := by
      change w ∈ N.addSubgroupOf L
      rw [← QuotientAddGroup.eq_zero_iff,← QuotientAddGroup.mk'_apply]
      unfold w
      rw [map_sub,map_nsmul,map_nsmul]
      exact sub_eq_zero.mpr eq
    let u : N := ⟨w.val,wm⟩
    let t := b.repr u
    have reconstruct : F.A *ᵥ (fun j => (t j:ℝ)) = (k:ℝ) • Y.col a - (l:ℝ) • Y.col d := by
      ext r
      have g := congrArg (fun v : N => v.val r) (b.sum_repr u)
      change (∑ j, t j • b j : N).val r = k • V r a - l • V r d at g
      change N.subtype (∑ j, t j • b j) r = _ at g
      rw [map_sum] at g
      simp only [AddSubgroup.subtype_apply,Finset.sum_apply,AddSubgroup.coe_zsmul,
        zsmul_eq_mul,nsmul_eq_mul] at g
      simp only [mulVec,dotProduct,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.col,transpose_apply,cast]
      unfold coordinates at h
      simp_rw [h,mul_comm _ (t _:ℝ)]
      exact_mod_cast g
    have u1 := congrArg (fun v => (F.Aᵀ*F.G) *ᵥ v) reconstruct
    rw [mulVec_mulVec,F.orth,mulVec_sub,mulVec_smul,mulVec_smul] at u1
    have col (a : Fin p) : (F.Aᵀ*F.G) *ᵥ Y.col a = X.col a := by
      rw [← mulVec_single_one,mulVec_mulVec,Matrix.mul_assoc,fixed,mulVec_single_one]
    rw [col,col] at u1
    have u2 := congrFun u1 i
    rw [mulVec_diagonal,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at u2
    refine ⟨t i,?_⟩
    unfold x c
    simp only [Matrix.col,transpose_apply] at u2
    rw [← mul_div_assoc,← mul_div_assoc,← sub_div,← u2,mul_comm _ (t i:ℝ),mul_div_assoc]
  have t := Stabilization.optimal hp (ι := ι) (Q := Q)
    ⟨x,z,c,y,pc,contraction x c pc parseval,
      fun i a => by unfold x; rw [mul_div_cancel₀ _ pp.ne']; exact hz i a,parseval,pair⟩
  rwa [← Nat.card_eq_fintype_card] at t
end CodeLattices.Projected
