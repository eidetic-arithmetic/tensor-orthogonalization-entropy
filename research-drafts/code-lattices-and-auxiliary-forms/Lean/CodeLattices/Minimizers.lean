module

public import CodeLattices.Edges

@[expose] public section
noncomputable section
namespace CodeLattices.Minimizers
open Finset Distribution Geometry Binary Minors Matching Classification Edges Matrix
variable {ι α : Type} [Fintype ι] [DecidableEq ι] (F : Frame ι)
def active := univ.filter fun i => q F i = 1

/-- Squared determinant of the complementary helper coordinates,
padded by the identity on the active columns. -/
def helper := (pad (active F)ᶜ (F.Aᵀ * mask F.pᶜ * F.A)).det

theorem factor (h : ∀ i, q F i = 0 ∨ q F i = 1) :
    (active F).card = F.p.card ∧ F.A.det^2 = (∏ i ∈ active F, F.c i)*helper F := by
  have m := mixed (active F) F.p (projection F)
  have e : pick (active F) (mask F.p * F.A) (mask F.pᶜ * F.A) = F.A := by
    ext k i
    rcases h i with g|g
    · by_cases t : k ∈ F.p
      · simp [pick,maskL,active,g,t,Splitting.inactive F i g k t]
      simp [pick,maskL,active,g,t]
    by_cases t : k ∈ F.p
    · simp [pick,maskL,active,g,t]
    simp [pick,maskL,active,g,t,Splitting.pure F i g k t]
  rw [e] at m
  have w : weight F (active F) = 1 := by
    apply mul_left_cancel₀ (nonsingular F)
    rw [weight,prob,← det_mul,m,mul_one]
  have t := minorIdentity F (active F) (by rw [w]; exact one_ne_zero)
  rw [w,mul_one] at t
  exact ⟨size F _ (by rw [w]; exact one_ne_zero),t⟩

variable [AddCommGroup α] [DecidableEq α] [Fintype α] (label : ι → α)

def pattern := (edges F).card = 2*pairs F label ∧
  ∀ i, q F i = 0 ∨ q F i = 1 ∧ (F.c i = 2 ∨ F.c i = 4)

omit [AddCommGroup α] in
theorem product (h : pattern F label) : F.A.det ^ 2 = optimum F label * helper F := by
  obtain ⟨a,t⟩ := factor F (fun i => (h.2 i).imp_right And.left)
  have g : edges F ⊆ active F := fun i hi => mem_filter.mpr ⟨mem_univ _,(info F hi).1⟩
  have e : (∏ i ∈ active F, F.c i)*(∏ i ∈ edges F, (2:ℝ)) = 4^F.p.card := by
    rw [← prod_sdiff g, mul_assoc,← prod_mul_distrib]
    have l : ∀ i ∈ active F \ edges F, F.c i = 4 := by
      intro i hi
      obtain ⟨hi,ne⟩ := mem_sdiff.mp hi
      have q1 := (mem_filter.mp hi).2
      rcases h.2 i with z|⟨u,r|r⟩
      · linarith
      · exact (ne (mem_filter.mpr ⟨mem_univ _,u,r⟩)).elim
      exact r
    rw [prod_congr rfl l,prod_congr (s₁ := edges F) rfl
      (g := fun _ => (4:ℝ)) (fun i hi => by rw [(info F hi).2.1]; norm_num),
      prod_sdiff g,prod_const,a]
  rw [prod_const,h.1,pow_mul,show (2:ℝ)^2=4 by norm_num] at e
  rw [t, eq_div_iff (by positivity : (4:ℝ)^pairs F label ≠ 0) |>.mpr e]
  rfl

theorem iffOptimal (H : Checks F label) :
    F.A.det ^ 2 = optimum F label ↔ pattern F label ∧ helper F = 1 := by
  constructor
  · intro h
    have g : pattern F label := (binaryBound F label H).2 h.le
    refine ⟨g,mul_left_cancel₀ (show optimum F label ≠ 0 by unfold optimum; positivity) ?_⟩
    rw [← product F label g,h,mul_one]
  rintro ⟨g,e⟩
  rw [product F label g,e,mul_one]
end CodeLattices.Minimizers
