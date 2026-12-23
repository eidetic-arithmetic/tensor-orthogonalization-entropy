module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

/-! Corollary 8.3. Absorb the minus sign in the right check map.
The input types are the coordinate spaces on either side of the cut. -/
noncomputable section
namespace CodeLattices.Cut
open Module LinearMap
variable {K X Y Z : Type} [Field K] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module K X] [Module K Y] [Module K Z]
  (A : X →ₗ[K] Z) (B : Y →ₗ[K] Z)

def code := ker (A.coprod (-B))

@[simp] theorem mem_code (x : X) (y : Y) :
    (x,y) ∈ code A B ↔ A x = B y := by
  simp [code, sub_eq_add_neg, ← sub_eq_zero]

def partialCheck : code A B →ₗ[K] Z :=
  A.comp ((LinearMap.fst K X Y).comp (code A B).subtype)

def zeroEquiv : ker (partialCheck A B) ≃ₗ[K] (ker A × ker B) where
  toFun u := (⟨u.val.val.1, u.property⟩, ⟨u.val.val.2, by
    have h := (mem_code A B _ _).mp u.val.property
    exact h.symm.trans (show A u.val.val.1 = 0 from u.property)⟩)
  invFun v := ⟨⟨(v.1.val, v.2.val), (mem_code A B _ _).mpr
    ((show A v.1.val = 0 from v.1.property).trans
      (show B v.2.val = 0 from v.2.property).symm)⟩, v.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev State := range (partialCheck A B)
abbrev Valid := {x : X // ∃ y, A x = B y}

def encode (x : Valid A B) : State A B :=
  ⟨A x.val, by
    obtain ⟨y,hy⟩ := x.property
    exact ⟨⟨(x.val,y), (mem_code A B _ _).mpr hy⟩, rfl⟩⟩

theorem onto : Function.Surjective (encode A B) := by
  rintro ⟨_, u, rfl⟩
  exact ⟨⟨u.val.1, u.val.2, (mem_code A B _ _).mp u.property⟩, rfl⟩

def Exact {M : Type} (send : Valid A B → M) (read : M → Y → Prop) :=
  ∀ x y, read (send x) y ↔ A x.val = B y

theorem achieves : Exact A B (encode A B) (fun m y => m.val = B y) :=
  fun _ _ => Iff.rfl

theorem determines {M : Type} {send : Valid A B → M} {read : M → Y → Prop}
    (h : Exact A B send read) {x x' : Valid A B} (e : send x = send x') :
    encode A B x = encode A B x' := by
  obtain ⟨y,hy⟩ := x.property
  have ht := (h x y).mpr hy
  rw [e] at ht
  exact Subtype.ext (hy.trans ((h x' y).mp ht).symm)

section
variable [FiniteDimensional K X] [FiniteDimensional K Y]

theorem count : Nat.card (State A B) = Nat.card K ^
    (finrank K (code A B) - finrank K (ker A) - finrank K (ker B)) := by
  have h := (partialCheck A B).finrank_range_add_finrank_ker
  rw [(zeroEquiv A B).finrank_eq, Module.finrank_prod] at h
  rw [Module.natCard_eq_pow_finrank (K := K)]
  congr 1
  unfold State
  omega

end

theorem lower {M : Type} [Finite M] {send : Valid A B → M} {read : M → Y → Prop}
    (h : Exact A B send read) : Nat.card (State A B) ≤ Nat.card M := by
  choose rep hr using onto A B
  apply Nat.card_le_card_of_injective (send ∘ rep)
  intro a b e
  exact (hr a).symm.trans ((determines A B h e).trans (hr b))

open Classical in
def total (x : X) : Option (State A B) :=
  if h : ∃ y, A x = B y then some (encode A B ⟨x,h⟩) else none

theorem total_exact (x : X) (y : Y) :
    (∃ m, total A B x = some m ∧ m.val = B y) ↔ A x = B y := by
  unfold total
  split
  · simp [encode]
  · rename_i h
    exact iff_of_false (by simp) (fun e => h ⟨y,e⟩)

theorem total_lower {M : Type} [Finite M] (send : X → M) (read : M → Y → Prop)
    (h : ∀ x y, read (send x) y ↔ A x = B y)
    (bad : X) (hbad : ∀ y, A bad ≠ B y) :
    Nat.card (Option (State A B)) ≤ Nat.card M := by
  choose rep hr using onto A B
  let f : Option (State A B) → M := fun o => o.elim (send bad) (fun m => send (rep m).val)
  have sep (m : State A B) : send bad ≠ send (rep m).val := by
    obtain ⟨y,hy⟩ := (rep m).property
    intro e
    exact hbad y ((h bad y).mp (e.symm ▸ (h _ y).mpr hy))
  apply Nat.card_le_card_of_injective f
  rintro (_|a) (_|b) e
  · rfl
  · exact (sep b e).elim
  · exact (sep a e.symm).elim
  · have ok : Exact A B (fun x => send x.val) read := fun x => h x.val
    exact congrArg some ((hr a).symm.trans ((determines A B ok (x := rep a) (x' := rep b) e).trans (hr b)))

end CodeLattices.Cut
