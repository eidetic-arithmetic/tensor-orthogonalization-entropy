module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! Theorem 8.2. Represent a binary word by the finite set of its ones.
Addition is symmetric difference. -/
namespace CodeLattices.Marked
open Finset
variable {ι : Type} [DecidableEq ι]

structure Binary (ι : Type) [DecidableEq ι] where
  words : Set (Finset ι)
  zero : ∅ ∈ words
  add : ∀ {s t}, s ∈ words → t ∈ words → ((s \ t) ∪ (t \ s)) ∈ words

def positive (C : Binary ι) (s : Finset ι) : Prop :=
  ∃ t ∈ C.words, t.Nonempty ∧ t ⊆ s

private theorem step (C D : Binary ι) (s : Finset ι)
    (h : positive C s → positive D s)
    (ih : ∀ t, t ⊂ s → (t ∈ C.words ↔ t ∈ D.words)) :
    s ∈ C.words → s ∈ D.words := by
  intro hs
  by_cases z : s = ∅
  · simpa [z] using D.zero
  obtain ⟨t,ht,ne,ts⟩ := h ⟨s,hs,nonempty_iff_ne_empty.mpr z,Subset.rfl⟩
  by_cases e : s ⊆ t
  · rwa [Subset.antisymm e ts]
  have ct := (ih t ⟨ts,e⟩).mpr ht
  have hu : s \ t ∈ C.words := by
    simpa [sdiff_eq_empty_iff_subset.mpr ts] using C.add hs ct
  have hd := D.add ((ih _ (sdiff_ssubset ts ne)).mp hu) ht
  have eq : ((s \ t) \ t ∪ (t \ (s \ t))) = s := by
    ext i
    simp only [mem_union, mem_sdiff]
    have hi : i ∈ t → i ∈ s := fun h' => ts h'
    tauto
  rwa [eq] at hd

theorem recover (C D : Binary ι) (h : ∀ s, positive C s ↔ positive D s) :
    C.words = D.words := by
  ext s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    exact ⟨step C D s (h s).mp ih, step D C s (h s).mpr (fun t ht => (ih t ht).symm)⟩

def repeatBlock (r : ℕ) (s : Finset ι) : Finset (ι × Fin r) := s ×ˢ univ

omit [DecidableEq ι] in
theorem triple_distance (s : Finset ι) (hs : s.Nonempty) :
    3 ≤ (repeatBlock 3 s).card := by
  simp [repeatBlock]
  have := card_pos.mpr hs
  omega

omit [DecidableEq ι] in
theorem block_test (s t : Finset ι) :
    repeatBlock 3 s ⊆ repeatBlock 3 t ↔ s ⊆ t := by
  constructor
  · intro h i hi
    exact (mem_product.mp (h (show (i, (0 : Fin 3)) ∈ repeatBlock 3 s from
      mem_product.mpr ⟨hi,mem_univ _⟩))).1
  · intro h x hx
    exact mem_product.mpr ⟨h (mem_product.mp hx).1, mem_univ _⟩

/-- Systematic check coefficients determine the membership of graph words. -/
def graph {k d : ℕ} (M : Fin k → Fin d → ZMod 2)
    (x : Fin k → ZMod 2) (y : Fin d → ZMod 2) : Prop :=
  ∀ j, y j = ∑ i, x i * M i j

theorem graphsDistinct {k d : ℕ} {M N : Fin k → Fin d → ZMod 2}
    (h : ∀ x y, graph M x y ↔ graph N x y) : M = N := by
  funext i j
  have e := (h (fun l => if l = i then 1 else 0) (M i)).mp
    (by intro t; simp) j
  simpa using e

theorem bits {k d b : ℕ}
    (send : (Fin k → Fin d → ZMod 2) → Fin b → Bool)
    (ok : ∀ M N, send M = send N → ∀ x y, graph M x y ↔ graph N x y) :
    k*d ≤ b := by
  have h := Fintype.card_le_of_injective send
    (fun M N e => graphsDistinct (ok M N e))
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_bool,
    ← pow_mul] at h
  rw [Nat.mul_comm]
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp h
end CodeLattices.Marked
