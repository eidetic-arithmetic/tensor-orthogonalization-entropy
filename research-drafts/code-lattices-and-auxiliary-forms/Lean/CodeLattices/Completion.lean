module

public import CodeLattices.Paley
public import CodeLattices.DualIndex

@[expose] public section
noncomputable section
namespace CodeLattices.Completion
open Matrix Finset Paley
variable {p : ℕ} [Fact p.Prime] (A : Matrix (Fin p) (Fin p) ℤ)

def frame : Matrix (Option (Fin p)) (Option (Fin p)) ℤ :=
  Matrix.of fun i j => match i,j with
    | none,none => 0
    | some _,none | none,some _ => 1
    | some a,some b => A a b

omit [Fact p.Prime] in
theorem orth (d : Design A) : (frame A)ᵀ * frame A =
    (p:ℤ) • (1 : Matrix (Option (Fin p)) (Option (Fin p)) ℤ) := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_option,Matrix.smul_apply,Matrix.one_apply]
  cases i <;> cases j <;> simp [frame,d.sums,d.cols,mul_ite]

def restrict : (Option (Fin p) → ℤ) →+ (Fin p → ZMod p) where
  toFun x i := (x (some i) : ZMod p)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def ambient := (code A).comap restrict

def residue (o : Fin p) : (Option (Fin p) → ℤ) →+ ZMod p where
  toFun x := ((x none + ∑ k, x (some k)*A k o : ℤ) : ZMod p)
  map_zero' := by simp
  map_add' := by intros; simp [add_mul,sum_add_distrib]; abel

omit [Fact p.Prime] in
theorem applyFrame (v : Option (Fin p) → ℤ) :
    (frame A *ᵥ v) none = ∑ i, v (some i) ∧
    ∀ k, (frame A *ᵥ v) (some k) = v none + ∑ i, A k i*v (some i) := by
  simp [mulVec,dotProduct,Fintype.sum_option,frame]

theorem image (o : Fin p) :
    (ambient A).map (residue A o) = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective a
  let x : Option (Fin p) → ℤ := fun i => if i = none then n else 0
  refine ⟨x,?_,by simp [x,residue]⟩
  change restrict x ∈ code A
  rw [show restrict x = 0 by ext; simp [restrict,x]]
  exact (code A).zero_mem

theorem kernel (d : Design A) (o : Fin p) (sums : ∀ k, ∑ i, A k i = 0)
    (x : Option (Fin p) → ℤ) (h : x ∈ ambient A) :
    x ∈ DualIndex.lattice (frame A) ↔ x ∈ (residue A o).ker := by
  change _ ↔ ((x none + ∑ k, x (some k)*A k o : ℤ):ZMod p) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨v,rfl⟩
    change (p:ℤ) ∣ (frame A *ᵥ v) none + ∑ k, (frame A *ᵥ v) (some k)*A k o
    rw [(applyFrame A v).1,coefficients A d _ (v none) (fun i => v (some i))
      (applyFrame A v).2]
    exact ⟨v (some o),by ring⟩
  obtain ⟨b,z,hz⟩ := represent A d (fun k => x (some k)) h
  rw [coefficients A d _ b z hz]
  rintro ⟨r,hr⟩
  let v : Option (Fin p) → ℤ := fun i => match i with
    | none => b
    | some j => z j + (r-z o)
  refine ⟨v,?_⟩
  change frame A *ᵥ v = x
  ext i
  cases i with
  | none =>
    rw [(applyFrame A v).1]
    simp [v,sum_add_distrib]
    linarith
  | some k =>
    rw [(applyFrame A v).2,hz]
    simp [v,mul_add,sum_add_distrib,← sum_mul,sums]

theorem price (d : Design A) (sums : ∀ k, ∑ i, A k i = 0) :
    DualIndex.lattice (frame A) ≤ ambient A ∧
    (DualIndex.lattice (frame A)).relIndex (ambient A) = p := by
  let o : Fin p := ⟨0,(Fact.out : p.Prime).pos⟩
  constructor
  · rintro _ ⟨v,rfl⟩
    refine ⟨v none,fun i => v (some i),fun k => ?_⟩
    change (((frame A *ᵥ v) (some k):ℤ):ZMod p) = _
    rw [(applyFrame A v).2]
  have e : (DualIndex.lattice (frame A)).addSubgroupOf (ambient A) =
      (residue A o).ker.addSubgroupOf (ambient A) := by
    ext x
    exact kernel A d o sums x x.property
  change ((DualIndex.lattice (frame A)).addSubgroupOf (ambient A)).index = p
  rw [e]
  change (residue A o).ker.relIndex (ambient A) = p
  rw [AddSubgroup.relIndex_ker,image,AddSubgroup.card_top,Nat.card_zmod]

theorem attain (hp : 5 ≤ p) (e : Fin p ≃ ZMod p) :
    let M := Q e e
    (frame M)ᵀ * frame M = (p:ℤ) • (1 : Matrix (Option (Fin p)) (Option (Fin p)) ℤ) ∧
    DualIndex.lattice (frame M) ≤ ambient M ∧
    (DualIndex.lattice (frame M)).relIndex (ambient M) = p := by
  have d := design hp e e
  refine ⟨orth _ d,price _ d ?_⟩
  intro k
  let g := e.trans (Equiv.subLeft (e k))
  exact (g.sum_comp (quadraticChar (ZMod p))).trans
    (quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega))
end CodeLattices.Completion
