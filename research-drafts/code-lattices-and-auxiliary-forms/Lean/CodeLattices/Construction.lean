module

public import Mathlib.GroupTheory.Index
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! The actual additive subgroups and indices in Construction A.
No primality assumption is needed in these arguments. -/
namespace CodeLattices.Construction
open Finset
variable {ι : Type}

def reduce (m : ℕ) : (ι → ℤ) →+ (ι → ZMod m) where
  toFun x i := (x i : ZMod m)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

theorem onto (m : ℕ) : Function.Surjective (reduce (ι := ι) m) := by
  intro c
  choose x hx using fun i => ZMod.intCast_surjective (c i)
  exact ⟨x,funext hx⟩

variable {m : ℕ} (C : AddSubgroup (ι → ZMod m))

def lattice := C.comap (reduce m)

theorem axes (x : ι → ℤ) :
    x ∈ (reduce m).ker ↔ ∃ y : ι → ℤ, ∀ i, x i = (m : ℤ) * y i := by
  constructor
  · intro hx
    have h := AddMonoidHom.mem_ker.mp hx
    choose y hy using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) m).mp (congrFun h i)
    exact ⟨y,hy⟩
  · rintro ⟨y,hy⟩
    apply AddMonoidHom.mem_ker.mpr
    funext i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) m).mpr ⟨y i,hy i⟩

theorem axes_le : (reduce m).ker ≤ lattice C := by
  intro x hx
  change reduce m x ∈ C
  rw [AddMonoidHom.mem_ker.mp hx]
  exact C.zero_mem

theorem coordinateIndex : (reduce m).ker.relIndex (lattice C) = Nat.card C := by
  rw [AddSubgroup.relIndex_ker]
  have e : (lattice C).map (reduce m) = C := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hv
      obtain ⟨x,rfl⟩ := onto m v
      exact ⟨x,hv,rfl⟩
  rw [e]

variable [Fintype ι]

theorem covolume : (lattice C).index * Nat.card C = m ^ Fintype.card ι := by
  rw [lattice, AddSubgroup.index_comap_of_surjective _ (onto m), C.index_mul_card,
    Nat.card_fun, Nat.card_zmod,Nat.card_eq_fintype_card]

def lengthSq (x : ι → ℤ) := ∑ i, x i ^ 2

theorem axisMinimum {x : ι → ℤ} (hx : x ∈ (reduce m).ker) (ne : x ≠ 0) :
    (m : ℤ)^2 ≤ lengthSq x := by
  obtain ⟨y,hy⟩ := (axes x).mp hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have nz : y i ≠ 0 := by
    intro e
    apply hi
    rw [hy,e,mul_zero]; rfl
  have h : (1:ℤ) ≤ y i ^ 2 := by
    have := sq_pos_of_ne_zero nz
    omega
  unfold lengthSq
  refine le_trans ?_ (single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i))
  rw [hy,mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) h

theorem minimum (h : ∀ x : ι → ℤ, reduce m x ∈ C → reduce m x ≠ 0 →
    (m:ℤ)^2-1 ≤ lengthSq x) (x : ι → ℤ) (hx : x ∈ lattice C) (ne : x ≠ 0) :
    (m:ℤ)^2-1 ≤ lengthSq x := by
  by_cases z : reduce m x = 0
  · exact le_trans (by omega) (axisMinimum (AddMonoidHom.mem_ker.mpr z) ne)
  exact h x hx z

theorem hamming (x : ι → ℤ) :
    ((univ.filter (fun i => reduce m x i ≠ 0)).card : ℤ) ≤ lengthSq x := by
  rw [← sum_boole, lengthSq]
  apply sum_le_sum
  intro i _
  split
  · rename_i h
    have nz : x i ≠ 0 := by
      intro e
      apply h
      change (x i : ZMod m) = 0
      rw [e,Int.cast_zero]
    have := sq_pos_of_ne_zero nz
    omega
  · exact sq_nonneg _

theorem binaryMinimum (D : AddSubgroup (ι → ZMod 2))
    (hd : ∀ c ∈ D, c ≠ 0 → 3 ≤ (univ.filter fun i => c i ≠ 0).card)
    (x : ι → ℤ) (hx : x ∈ lattice D) (ne : x ≠ 0) : 3 ≤ lengthSq x := by
  apply minimum D _ x hx ne
  intro y hy nz
  have := hd _ hy nz
  have := hamming (m := 2) y
  norm_num
  omega
end CodeLattices.Construction
