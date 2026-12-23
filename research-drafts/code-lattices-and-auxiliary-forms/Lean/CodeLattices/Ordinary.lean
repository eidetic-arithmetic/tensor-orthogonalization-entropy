module

public import CodeLattices.Stabilization
public import CodeLattices.Cube

@[expose] public section
noncomputable section
namespace CodeLattices.Ordinary
open Finset
variable {p : ℕ} [Fact p.Prime]

structure Frame (p : ℕ) where
  z : Fin p → Fin p → ℤ
  b : Fin p → ℤ
  x : Fin p → Fin p → ℝ
  c : Fin p → ℝ
  center : ∀ i a, (p:ℝ)*x i a = p*(z i a:ℝ) - ↑(∑ j, z i j)
  pos : ∀ i, 0 < c i
  orth : ∀ i j, ∑ a, x i a*x j a = (if i=j then c i else 0) - b i*b j
  rows : ∀ a, ∑ i, x i a ^ 2/c i = 1-1/(p:ℝ)
  last : ∑ i, (b i:ℝ)^2/c i = 1

variable (F : Frame p)

def v (a : Option (Fin p)) (i : Fin p) : ℝ :=
  match a with
  | none => F.b i
  | some j => F.x i j

theorem oneOutside : ∃ j : Fin p, ∀ i, i ≠ j →
    ((∑ a, F.z i a : ℤ) : ZMod p) = 0 := by
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  by_cases h : ∃ j, ((∑ a, F.z j a : ℤ) : ZMod p) ≠ 0
  · obtain ⟨j,hj⟩ := h
    refine ⟨j,fun i ij => ?_⟩
    have z : ∑ a, F.x i a = 0 := by
      apply mul_left_cancel₀ pp.ne'
      rw [mul_zero,mul_sum]
      simp_rw [F.center]
      rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Int.cast_sum,sub_self]
    have e := F.orth i j
    simp only [ite_eq_right ij,zero_sub] at e
    have g : (p:ℝ)*∑ a, F.x i a*F.x j a =
        p*(∑ a, (F.z i a:ℝ)*F.z j a) - ↑(∑ a, F.z i a)*↑(∑ a, F.z j a) := by
      calc
        _ = ∑ a, F.x i a*(p*(F.z j a:ℝ)-↑(∑ a, F.z j a)) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro a _
          rw [← F.center,mul_left_comm]
        _ = _ := by
          simp only [mul_sub,sum_sub_distrib,← sum_mul,z,zero_mul,sub_zero]
          rw [mul_sum,Int.cast_sum (f := F.z j),mul_sum,← sum_sub_distrib]
          apply sum_congr rfl
          intro a _
          rw [mul_left_comm (F.x i a),← mul_assoc,F.center,sub_mul,mul_assoc]
    rw [e] at g
    have t : (∑ a, F.z i a)*(∑ a, F.z j a) =
        (p:ℤ)*((∑ a, F.z i a*F.z j a)+F.b i*F.b j) := by
      push_cast at g
      apply Int.cast_injective (α := ℝ)
      push_cast
      linarith
    exact (mul_eq_zero.mp (show ((∑ a, F.z i a : ℤ) : ZMod p) *
        ((∑ a, F.z j a : ℤ) : ZMod p) = 0 by
      rw [← Int.cast_mul,t,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul])).resolve_right hj
  push Not at h
  exact ⟨⟨0,(Fact.out : p.Prime).pos⟩,fun i _ => h i⟩

theorem retain : ∃ S : Finset (Fin p), p-2 ≤ S.card ∧
    (∀ a i, i ∈ S → ∃ n : ℤ, v F a i = n) ∧
    ∀ a, ∑ i ∈ S, v F a i ^ 2/F.c i < 1 := by
  obtain ⟨j,hj⟩ := oneOutside F
  have nz : ∃ k, F.b k ≠ 0 := by
    by_contra! h
    have e := F.last
    simp [h] at e
  obtain ⟨k,hk⟩ := nz
  let S := (univ.erase k).erase j
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨S,?_,?_,?_⟩
  · unfold S
    by_cases g : j ∈ univ.erase k
    · rw [card_erase_of_mem g,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      omega
    rw [erase_eq_of_notMem g,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  · rintro (_|a) i hi
    · exact ⟨F.b i,rfl⟩
    obtain ⟨l,hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hj i (mem_erase.mp hi).1)
    refine ⟨F.z i a-l,mul_left_cancel₀ pp.ne' ?_⟩
    simp only [v,F.center,hl,Int.cast_sub,Int.cast_mul,Int.cast_natCast,mul_sub]
  rintro (_|a)
  · have e := F.last
    rw [← sum_erase_add _ _ (mem_univ k)] at e
    have t := div_pos (sq_pos_of_ne_zero (show (F.b k:ℝ) ≠ 0 by exact_mod_cast hk)) (F.pos k)
    exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (erase_subset j (univ.erase k))
      (fun i _ _ => div_nonneg (sq_nonneg _) (F.pos i).le)) (by simp only [v]; linarith)
  exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => div_nonneg (sq_nonneg _) (F.pos i).le))
    (by simp only [v,F.rows]; exact sub_lt_self _ (by positivity))

omit [Fact p.Prime] in
theorem inject (d : Fin p → ℤ)
    (zero : ∀ a, ∑ i, (d i:ℝ)*v F a i/F.c i = 0) : d = 0 := by
  funext j
  have h : ∑ i, (d i:ℝ)/F.c i * ((∑ a, F.x i a*F.x j a) + F.b i*F.b j) = 0 := by
    simp only [mul_add,mul_sum,sum_add_distrib]
    rw [sum_comm]
    simp only [← mul_assoc]
    simp only [← sum_mul]
    simp only [div_mul_eq_mul_div]
    have t (a : Fin p) : ∑ i, (d i:ℝ)*F.x i a/F.c i = 0 := zero (some a)
    have u : ∑ i, (d i:ℝ)*F.b i/F.c i = 0 := zero none
    simp [t,u]
  simp only [F.orth,sub_add_cancel,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,
    div_mul_cancel₀ _ (F.pos j).ne'] at h
  exact_mod_cast h

/-- The integral relations between the columns of the dual frame.
Its index is the cardinality of the dual quotient. -/
def relations : AddSubgroup (Fin p → ℤ) where
  carrier := {d | ∀ a, ∃ y : ℤ, (y:ℝ) = ∑ i, (d i:ℝ)*v F a i/F.c i}
  zero_mem' := by intro a; exact ⟨0,by simp⟩
  add_mem' := by
    intro d e hd he a
    obtain ⟨x,hx⟩ := hd a
    obtain ⟨y,hy⟩ := he a
    exact ⟨x+y,by simp [add_mul,add_div,sum_add_distrib,hx,hy]⟩
  neg_mem' := by
    intro d hd a
    obtain ⟨x,hx⟩ := hd a
    exact ⟨-x,by simp [hx,neg_div,sum_neg_distrib]⟩

theorem ordinary [Finite ((Fin p → ℤ) ⧸ relations F)] :
    2^(p-2) ≤ (relations F).index := by
  obtain ⟨S,sz,intg,lt⟩ := retain F
  let E : (↥S → ℤ) →+ (Fin p → ℤ) :=
    { toFun := fun d i => if h : i ∈ S then d ⟨i,h⟩ else 0
      map_zero' := by ext i; simp
      map_add' := by intro d e; ext i; by_cases h : i ∈ S <;> simp [h] }
  have inj : Function.Injective E := by
    intro d e h
    funext i
    simpa [E,i.property] using congrFun h i.val
  choose w hw using fun a (i : ↥S) => intg a i i.property
  have m (a : Option (Fin p)) : ∑ i : ↥S, (w a i:ℝ)^2/F.c i < 1 := by
    have h := lt a
    rw [sum_subtype S (fun i => Iff.rfl)] at h
    simp_rw [← hw]
    exact h
  have g (d : ↥S → ℤ) (a : Option (Fin p)) :
      ∑ i, (E d i:ℝ)*v F a i/F.c i = ∑ i : ↥S, (d i:ℝ)*(w a i:ℝ)/F.c i := by
    rw [← sum_subset (subset_univ S) (by intro i _ h; simp [E,h]),
      sum_subtype S (fun i => Iff.rfl)]
    apply sum_congr rfl
    intro i _
    simp [E,i.property,hw]
  have t : 2^Fintype.card ↥S ≤ (relations F).index := by
    apply Cube.cubeIndex (relations F) E inj w (fun i => F.c i) (fun i => F.pos i) m
    intro d hd
    choose y hy using (show ∀ a, ∃ y : ℤ, (y:ℝ) = ∑ i, (E d i:ℝ)*v F a i/F.c i from hd)
    refine ⟨y,fun a => (hy a).trans (g d a),fun z => inject F _ ?_⟩
    intro a
    rw [← hy,z]
    simp
  rw [Fintype.card_coe] at t
  exact le_trans (Nat.pow_le_pow_right (by decide) sz) t
end CodeLattices.Ordinary
