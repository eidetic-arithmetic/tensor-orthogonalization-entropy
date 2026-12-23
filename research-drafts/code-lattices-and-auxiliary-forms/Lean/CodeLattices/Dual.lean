module

public import CodeLattices.Construction
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

@[expose] public section
/-! Corollary 14.5. Count the annihilator by summing one character
in two orders. This includes nonfree codes over composite moduli. -/
namespace CodeLattices.Dual
open Finset
variable {ι : Type} [Fintype ι] {m : ℕ}

def annihilator (C : AddSubgroup (ι → ZMod m)) : AddSubgroup (ι → ZMod m) where
  carrier := {y | ∀ x ∈ C, ∑ i, x i * y i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro y z hy hz x hx
    simp only [Pi.add_apply,mul_add,sum_add_distrib,hy x hx,hz x hx,add_zero]
  neg_mem' := by
    intro y hy x hx
    simp only [Pi.neg_apply,mul_neg,sum_neg_distrib,hy x hx,neg_zero]

private theorem cancel {G K : Type} [AddCommGroup G] [Fintype G] [Field K]
    (ψ : AddChar (ZMod m) K) (faith : ∀ z, ψ z = 1 ↔ z = 0)
    (f : G → ZMod m) (add : ∀ x y, f (x+y) = f x + f y)
    (v : G) (ne : f v ≠ 0) : ∑ x, ψ (f x) = 0 := by
  have h := Equiv.sum_comp (Equiv.addLeft v) (fun x => ψ (f x))
  change ∑ x, ψ (f (v+x)) = ∑ x, ψ (f x) at h
  simp_rw [add,AddChar.map_add_eq_mul, ← mul_sum] at h
  exact (mul_eq_zero.mp (show (ψ (f v)-1) * (∑ x, ψ (f x)) = 0 by
    rw [sub_mul,one_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr (mt (faith _).mp ne))

variable [NeZero m]

private theorem countChar (C : AddSubgroup (ι → ZMod m)) {K : Type} [Field K] [CharZero K]
    (ψ : AddChar (ZMod m) K) (faith : ∀ z, ψ z = 1 ↔ z = 0) :
    Nat.card (annihilator C) * Nat.card C = m ^ Fintype.card ι := by
  classical
  let := Fintype.ofFinite C
  let := Fintype.ofFinite (annihilator C)
  let f (x : C) (y : ι → ZMod m) := ψ (∑ i, x.val i * y i)
  have row (x : C) : ∑ y, f x y =
      if x = 0 then (Fintype.card (ι → ZMod m) : K) else 0 := by
    split
    · rename_i e; subst x; simp [f, AddChar.map_zero_eq_one]
    · rename_i e
      have nz : x.val ≠ 0 := fun h => e (Subtype.ext h)
      obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
      apply cancel ψ faith (fun y => ∑ i, x.val i * y i) _ (fun i => if i = j then 1 else 0)
      · simpa [mul_ite] using hj
      · intro u v; simp [mul_add,sum_add_distrib]
  have col (y : ι → ZMod m) : ∑ x, f x y =
      if y ∈ annihilator C then (Fintype.card C : K) else 0 := by
    split
    · rename_i hy
      have h (x : C) : f x y = 1 := by
        apply (faith _).mpr
        exact hy x.val x.property
      simp [h]
    · rename_i hy
      change ¬∀ x ∈ C, ∑ i, x i * y i = 0 at hy
      push Not at hy
      obtain ⟨x,hx,hne⟩ := hy
      exact cancel ψ faith (fun u : C => ∑ i, u.val i * y i)
        (by intro u v; simp [add_mul,sum_add_distrib]) ⟨x,hx⟩ hne
  have h := sum_comm (s := univ) (t := univ) (f := f)
  simp_rw [row,col] at h
  rw [Fintype.sum_ite_eq',← sum_filter,sum_const,nsmul_eq_mul] at h
  have he : Fintype.card (annihilator C) = (univ.filter (fun y => y ∈ annihilator C)).card :=
    Fintype.card_subtype _
  rw [← he,Fintype.card_fun,ZMod.card] at h
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact_mod_cast h.symm

theorem count (C : AddSubgroup (ι → ZMod m)) :
    Nat.card (annihilator C) * Nat.card C = m ^ Fintype.card ι := by
  let χ := AddChar.primitiveZModChar ⟨m,NeZero.pos _⟩ ℚ
    (show (m : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne _))
  exact countChar C χ.char (χ.prim.zmod_char_eq_one_iff m)

theorem double (C : AddSubgroup (ι → ZMod m)) : annihilator (annihilator C) = C := by
  classical
  have h : C ≤ annihilator (annihilator C) := by
    intro x hx y hy
    simp_rw [mul_comm (y _) (x _)]
    exact hy x hx
  have e : Nat.card (annihilator (annihilator C)) = Nat.card C := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(annihilator C)))
    rw [count, Nat.mul_comm, count]
  exact (AddSubgroup.eq_of_le_of_card_ge h e.le).symm

omit [NeZero m] in
/-- At the scale m, testing the dual amounts to divisibility of every
integer pairing. This equivalence does not require a field. -/
theorem dualTest (C : AddSubgroup (ι → ZMod m)) (z : ι → ℤ) :
    z ∈ Construction.lattice (annihilator C) ↔
    ∀ x ∈ Construction.lattice C, (m : ℤ) ∣ ∑ i, x i * z i := by
  have cast (x : ι → ℤ) : (m : ℤ) ∣ ∑ i, x i * z i ↔
      ∑ i, Construction.reduce m x i * Construction.reduce m z i = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sum]
    simp only [Int.cast_mul]
    rfl
  constructor
  · intro h x hx
    exact (cast x).mpr (h _ hx)
  · intro h y hy
    obtain ⟨x,rfl⟩ := Construction.onto m y
    exact (cast x).mp (h x hy)

theorem indexProduct (C : AddSubgroup (ι → ZMod m)) :
    (Construction.reduce m).ker.relIndex (Construction.lattice C) *
      (Construction.reduce m).ker.relIndex (Construction.lattice (annihilator C)) =
      m ^ Fintype.card ι := by
  rw [Construction.coordinateIndex, Construction.coordinateIndex,Nat.mul_comm,count]

theorem recover (C D : AddSubgroup (ι → ZMod m))
    (same : ∀ y : ι → ZMod m, (∀ x ∈ C, ∑ i, x i * y i = 0) ↔
      ∀ x ∈ D, ∑ i, x i * y i = 0) : C = D := by
  have h : annihilator C = annihilator D := by ext y; exact same y
  exact (double C).symm.trans ((congrArg annihilator h).trans (double D))
end CodeLattices.Dual
