module

public import CodeLattices.Minimizers
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

@[expose] public section
noncomputable section
namespace CodeLattices.Index
open Finset Distribution Classification Matching Minimizers Module
open Classical
variable {ι α : Type} [Fintype ι] [DecidableEq ι] (F : Frame ι)
  (N : AddSubgroup (ι → ℤ)) (b : Basis ι ℤ N)

def coordinates := ∀ i j, F.A i j = (((b j).val i : ℤ) : ℝ)

theorem index (h : coordinates F N b) : (N.index:ℝ)^2 = F.A.det^2 := by
  let Z := (Pi.basisFun ℤ ι).toMatrix fun j => (b j).val
  have e : F.A = (Int.castRingHom ℝ).mapMatrix Z := by
    ext i j
    change F.A i j = (Z i j:ℝ)
    rw [h]
    simp [Z,Basis.toMatrix_apply]
  rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ ι) N b,Basis.det_apply,
    Nat.cast_natAbs,Int.cast_abs,sq_abs,e,← RingHom.map_det]
  rfl

def project (P : Finset ι) (m : ℕ) : (ι → ℤ) →+ (↥P → ZMod m) where
  toFun x i := x i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

omit [Fintype ι] [DecidableEq ι] in
theorem onto (P : Finset ι) (m : ℕ) : Function.Surjective (project P m) := by
  intro c
  choose z hz using fun i => ZMod.intCast_surjective (c i)
  exact ⟨fun i => if h : i ∈ P then z ⟨i,h⟩ else 0,
    by ext i; simp [project,i.property,hz]⟩

variable {m : ℕ} (C : AddSubgroup (↥F.p → ZMod m))

def ambient := C.comap (project F.p m)

theorem volume : (ambient F C).index * Nat.card C = m ^ F.p.card := by
  rw [ambient,AddSubgroup.index_comap_of_surjective _ (onto _ _),C.index_mul_card,
    Nat.card_fun,Nat.card_zmod,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem scale (h : coordinates F N b) (sub : N ≤ ambient F C) :
    ((N.relIndex (ambient F C):ℝ) * (m:ℝ)^F.p.card)^2 =
      F.A.det^2*(Nat.card C:ℝ)^2 := by
  rw [← index F N b h,← mul_pow]
  congr 1
  exact_mod_cast (show N.relIndex (ambient F C) * m ^ F.p.card = N.index * Nat.card C by
    rw [← volume F C,← mul_assoc,AddSubgroup.relIndex_mul_index sub])

theorem translate (h : coordinates F N b) (sub : N ≤ ambient F C) (hm : 0 < m)
    (r : ℕ) (hr : 0 < r) :
    ((m:ℝ)^2)^F.p.card / (r:ℝ)^2 ≤ F.A.det^2 ↔
    Nat.card C ≤ r * N.relIndex (ambient F C) := by
  have t := scale F N b C h sub
  have u := volume F C
  have cp : 0 < Nat.card C := Nat.pos_of_ne_zero (fun e => by
    rw [e,mul_zero] at u; exact (pow_pos hm F.p.card).ne u)
  rw [div_le_iff₀ (by positivity),← mul_le_mul_iff_left₀
    (show (0:ℝ)<(Nat.card C:ℝ)^2 by positivity),mul_right_comm _ ((r:ℝ)^2),← t,
    ← pow_mul,mul_comm 2 F.p.card,pow_mul,← mul_pow,← mul_pow,
    sq_le_sq₀ (by positivity) (by positivity)]
  rw [mul_comm _ (Nat.card C:ℝ),mul_assoc,mul_comm ((m:ℝ)^F.p.card),
    ← mul_assoc,mul_comm _ (r:ℝ),mul_assoc,mul_comm _ ((m:ℝ)^F.p.card)]
  rw [mul_comm _ (Nat.card C:ℝ),← mul_assoc (r:ℝ),mul_le_mul_iff_left₀ (show 0 < (m:ℝ)^F.p.card by positivity)]
  norm_cast

variable [AddCommGroup α] [DecidableEq α] [Fintype α] (label : ι → α)
  (B : AddSubgroup (↥F.p → ZMod 2))

omit [DecidableEq α] [Fintype α] in
theorem checks (h : coordinates F N b) (sub : N ≤ ambient F B)
    (two : ∀ a : α, a+a = 0) (nz : ∀ i ∈ F.p, label i ≠ 0)
    (check : ∀ x ∈ B, ∑ i : ↥F.p, (if x i ≠ 0 then label i else 0) = 0) :
    Checks F label := by
  refine ⟨two,nz,fun j => ?_⟩
  have e := check _ (show project F.p 2 (b j).val ∈ B from sub (b j).property)
  apply Eq.trans _ e
  rw [← sum_attach F.p]
  apply sum_congr (by rfl)
  intro i _
  have w : (∃ z : ℤ, F.A i j = ↑(2*z+1)) ↔ project F.p 2 (b j).val i ≠ 0 := by
    rw [h]
    change _ ↔ ¬ (((b j).val i:ℤ) : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_cast
    rw [← even_iff_two_dvd, Int.not_even_iff_odd, odd_iff_exists_bit1]
  simp only [w]

theorem binary (h : coordinates F N b) (sub : N ≤ ambient F B)
    (two : ∀ a : α, a+a = 0) (nz : ∀ i ∈ F.p, label i ≠ 0)
    (check : ∀ x ∈ B, ∑ i : ↥F.p, (if x i ≠ 0 then label i else 0) = 0) :
    Nat.card B ≤ 2 ^ pairs F label * N.relIndex (ambient F B) := by
  apply (translate F N b B h sub (by decide) _ (by positivity)).mp
  push_cast
  rw [← pow_mul _ (pairs F label),mul_comm (pairs F label),pow_mul]
  norm_num
  exact (binaryBound F label (checks F N b label B h sub two nz check)).1
end CodeLattices.Index
