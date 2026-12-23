module

public import CodeLattices.Realization

@[expose] public section
noncomputable section
namespace CodeLattices.BinaryCode
open Matrix Finset Distribution Minors Classification Matching Minimizers Module Index
open Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Frame ι)

def shrink (P : Finset ι) (sub : P ⊆ F.p) : Frame ι :=
  { F with
    p := P
    primary := by
      have g : mask F.p * mask P = mask P := by
        ext i j
        rw [maskL]
        by_cases h : i ∈ F.p
        · simp [h]
        have n : i ∉ P := fun k => h (sub k)
        simp [h,mask,diagonal_apply,n]
      calc
        _ = F.G * (mask F.p * mask P) := by rw [g]
        _ = _ := by rw [← Matrix.mul_assoc,F.primary,g]
    helper := by
      have e : mask F.p = mask P + mask (F.p \ P) := by
        ext i j
        by_cases h : i ∈ P
        · simp [mask,diagonal_apply,h,sub h]
        simp [mask,diagonal_apply,h]
      have h := F.helper.add (show (mask (F.p \ P)).PosSemidef from
        posSemidef_diagonal_iff.mpr (by intro i; split <;> simp))
      rw [e] at h
      convert h using 1
      abel }

variable (B : AddSubgroup (↥F.p → ZMod 2))
def live := F.p.filter fun i => Moduli.label F B i ≠ 0
def core := shrink F (live F B) (filter_subset _ _)
def savings := (F.p \ live F B).card + pairs (core F B) (Moduli.label F B)

theorem threshold :
    optimum (core F B) (Moduli.label F B) =
      (4:ℝ)^F.p.card / 4^savings F B := by
  have w := card_sdiff_add_card_eq_card (show live F B ⊆ F.p from filter_subset _ _)
  unfold optimum savings
  change (4:ℝ)^(live F B).card / _ = _
  conv_rhs => lhs; rw [← w,pow_add]
  rw [pow_add,mul_div_mul_left _ _ (by positivity)]

theorem labels (N : AddSubgroup (ι → ℤ)) (b : Basis ι ℤ N)
    (h : coordinates F N b) (sub : N ≤ ambient F B) :
    Checks (core F B) (Moduli.label F B) := by
  refine ⟨Moduli.exponent F B,fun i hi => (mem_filter.mp hi).2,fun j => ?_⟩
  have t := Moduli.parity F B _ (show project F.p 2 (b j).val ∈ B from sub (b j).property)
  change ∑ k ∈ live F B, (if ∃ z : ℤ, F.A k j = ↑(2*z+1)
    then Moduli.label F B k else 0) = 0
  rw [sum_subset (show live F B ⊆ F.p from filter_subset _ _) (by
    intro k hk hn
    have u : Moduli.label F B k = 0 := by by_contra a; exact hn (mem_filter.mpr ⟨hk,a⟩)
    simp [u])]
  apply Eq.trans _ t
  rw [← sum_attach F.p]
  apply sum_congr (by rfl)
  intro i _
  have w : (∃ z : ℤ, F.A i j = ↑(2*z+1)) ↔ project F.p 2 (b j).val i ≠ 0 := by
    rw [h]
    change _ ↔ ¬ (((b j).val i:ℤ) : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_cast
    rw [← even_iff_two_dvd,Int.not_even_iff_odd,odd_iff_exists_bit1]
  simp only [w]

theorem lower (N : AddSubgroup (ι → ℤ)) (b : Basis ι ℤ N)
    (h : coordinates F N b) (sub : N ≤ ambient F B) :
    Nat.card B ≤ 2^savings F B * N.relIndex (ambient F B) := by
  apply (translate F N b B h sub (by decide) _ (by positivity)).mp
  have l := (binaryBound _ _ (labels F B N b h sub)).1
  rw [threshold] at l
  push_cast
  rw [← pow_mul _ (savings F B),mul_comm (savings F B),pow_mul]
  norm_num
  exact l

def primary := univ.filter fun i : ↥F.p => Moduli.label F B i ≠ 0

theorem compare :
    (primary F B).card + (F.p \ live F B).card = F.p.card ∧
    Realization.count (fun i : ↥F.p => Moduli.label F B i) (primary F B) =
      pairs (core F B) (Moduli.label F B) := by
  have w (t : ι → Prop) [DecidablePred t] :
      ((primary F B).filter fun i : ↥F.p => t i).card = ((live F B).filter t).card := by
    apply card_bij (fun i _ => i.val)
    · intro i hi
      simpa [primary,live,i.property] using hi
    · intro i _ j _ h; exact Subtype.ext h
    intro i hi
    have h := (mem_filter.mp (mem_filter.mp hi).1).1
    exact ⟨⟨i,h⟩,by simpa [primary,live,h] using hi,rfl⟩
  constructor
  · have t := w fun _ => True
    simp at t
    rw [t,add_comm]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  unfold Realization.count pairs
  apply sum_congr rfl
  intro a _
  rw [w (fun i => Moduli.label F B i = a)]
  rfl

theorem attain :
    ∃ A : Matrix ↥F.p ↥F.p ℤ, A.det ≠ 0 ∧
      DualIndex.lattice A ≤ Construction.lattice B ∧
      (∀ i j, i ≠ j → (Aᵀ*A) i j = 0) ∧
      Nat.card B = 2^savings F B * (DualIndex.lattice A).relIndex (Construction.lattice B) := by
  let f (i : ↥F.p) := Moduli.label F B i
  have pair (i j : ↥F.p) (_ : i ≠ j) (h : f i = f j) :
      Pi.single i (1:ZMod 2) + Pi.single j 1 ∈ B := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    rw [← QuotientAddGroup.mk'_apply,map_add]
    have l (k : ↥F.p) : QuotientAddGroup.mk' B (Pi.single k 1) = f k := by
      simp [f,Moduli.label]
    rw [l,l,h,Moduli.exponent]
  have free (i : ↥F.p) (n : i ∉ primary F B) : Pi.single i (1:ZMod 2) ∈ B := by
    simpa [primary,Moduli.label,i.property] using n
  obtain ⟨A,ha,sub,orth,g⟩ := Realization.attain B f pair _ free
  refine ⟨A,ha,sub,orth,?_⟩
  have t := compare F B
  unfold f at g
  rw [t.2] at g
  have q : 2^savings F B * (DualIndex.lattice A).index = 2^F.p.card := by
    rw [DualIndex.determinant _ ha]
    apply Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0)
    dsimp only
    rw [mul_pow,← pow_mul,mul_comm (savings F B),pow_mul,← pow_mul _ F.p.card,mul_comm F.p.card,
      pow_mul]
    have h := congrArg Int.natAbs g
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_pow] at h
    change A.det.natAbs^2 * 4^pairs (core F B) (Moduli.label F B) = 4^(primary F B).card at h
    change 4^savings F B * A.det.natAbs^2 = 4^F.p.card
    unfold savings
    rw [pow_add,mul_assoc,mul_comm _ (A.det.natAbs^2),h,← pow_add,add_comm,t.1]
  have c := Construction.covolume B
  rw [Fintype.card_coe] at c
  have pos : 0 < (Construction.lattice B).index := Nat.pos_of_ne_zero (by
    intro h
    rw [h,zero_mul] at c
    exact (pow_ne_zero _ (by decide : (2:ℕ)≠0)) c.symm)
  apply Nat.mul_right_cancel pos
  rw [mul_comm (Nat.card B),c,mul_assoc,AddSubgroup.relIndex_mul_index sub,q]

theorem equality (N : AddSubgroup (ι → ℤ)) (b : Basis ι ℤ N)
    (h : coordinates F N b) (sub : N ≤ ambient F B) :
    Nat.card B = 2^savings F B * N.relIndex (ambient F B) ↔
      pattern (core F B) (Moduli.label F B) ∧ helper (core F B) = 1 := by
  rw [← iffOptimal _ _ (labels F B N b h sub),threshold]
  have t := scale F N b B h sub
  have cp : 0 < (Nat.card B:ℝ) := by exact_mod_cast Nat.card_pos
  push_cast at t
  rw [mul_pow,← pow_mul,mul_comm F.p.card 2,pow_mul] at t
  norm_num only [Nat.cast_ofNat,show (2:ℝ)^2 = 4 by norm_num] at t
  change _ ↔ F.A.det^2 = _
  rw [eq_div_iff (by positivity)]
  have d : F.A.det^2 ≠ 0 := (sq_pos_of_ne_zero (nonsingular F)).ne'
  have w : ((2:ℝ)^savings F B * N.relIndex (ambient F B))^2 =
      4^savings F B * (N.relIndex (ambient F B):ℝ)^2 := by
    rw [mul_pow,← pow_mul,mul_comm (savings F B),pow_mul]
    norm_num
  have a := (sq_eq_sq₀ cp.le (show 0 ≤ (2:ℝ)^savings F B * N.relIndex (ambient F B) by positivity))
  rw [w] at a
  constructor
  · intro e
    have v := a.mpr (by exact_mod_cast e)
    have nz : (N.relIndex (ambient F B):ℝ)^2 ≠ 0 := by
      intro z; rw [z,mul_zero] at v; exact (sq_pos_of_pos cp).ne v.symm
    apply mul_right_cancel₀ nz
    rw [mul_assoc,← v,← t,mul_comm]
  intro e
  exact_mod_cast (a.mp (mul_left_cancel₀ d (by rw [← t,← mul_assoc,e,mul_comm])))
end CodeLattices.BinaryCode
