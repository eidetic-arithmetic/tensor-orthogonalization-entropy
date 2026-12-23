module

public import CodeLattices.Triples

@[expose] public section
noncomputable section
namespace CodeLattices.Classification
open Classical
open Real Finset Distribution Geometry Binary Radical Triples Matching
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup α]
  (F : Frame ι) (label : ι → α)

/-- Zero check columns are assigned to the helper block before this test. -/
structure Checks : Prop where
  binary : ∀ a : α, a+a = 0
  nonzero : ∀ k ∈ F.p, label k ≠ 0
  parity : ∀ i, ∑ k ∈ F.p, (if ∃ z : ℤ, F.A k i = ↑(2*z+1) then label k else 0) = 0

theorem small (H : Checks F label) (i : ι) (h : q F i*F.c i < 4) :
    ∑ k ∈ supp F i, label k = 0 := by
  have e : supp F i = F.p.filter (fun k => ∃ z : ℤ, F.A k i = ↑(2*z+1)) := by
    ext k
    constructor
    · intro hk
      refine mem_filter.mpr ⟨(mem_filter.mp hk).1,?_⟩
      rcases unit F i h k hk with t|t
      · exact ⟨0,by norm_num [t]⟩
      exact ⟨-1,by norm_num [t]⟩
    intro hk
    obtain ⟨v,z,g⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨v,by rw [g]; exact_mod_cast (show 2*z+1 ≠ 0 by omega)⟩
  rw [e,sum_filter,H.parity]

theorem lengths (H : Checks F label) : shape F := by
  intro i
  by_cases h : q F i*F.c i < 4
  · have e := cardinal F i h
    have u : (supp F i).card < 4 := by rw [← e] at h; exact_mod_cast h
    have n : (supp F i).card ≠ 1 := by
      intro t
      obtain ⟨k,hk⟩ := card_eq_one.mp t
      have v := small F label H i h
      rw [hk,sum_singleton] at v
      exact H.nonzero k (mem_filter.mp (show k ∈ supp F i by simp [hk])).1 v
    interval_cases w : (supp F i).card <;> norm_num [w] at e n
    · left; exact e.resolve_right (F.pos i).ne'
    · exact Or.inr (Or.inl e.symm)
    exact Or.inr (Or.inr (Or.inl e.symm))
  exact Or.inr (Or.inr (Or.inr (le_of_not_gt h)))

theorem distinct (H : Checks F label) (i : ι) (h : three F i) :
    Set.InjOn label (supp F i : Set ι) := by
  intro a ha b hb eq
  by_contra n
  have u : ({a,b} : Finset ι) ⊆ supp F i := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl <;> assumption
  have t := card_sdiff_of_subset u
  rw [size3 F i h,card_pair n] at t
  obtain ⟨c,hc⟩ := card_eq_one.mp t
  have w := sum_sdiff u (f := label)
  rw [hc,sum_singleton,sum_pair n,eq,H.binary,add_zero,
    small F label H i (by linarith [((tripleLive F i).mp h).2])] at w
  have v : c ∈ supp F i := (mem_sdiff.mp (show c ∈ supp F i \ {a,b} by simp [hc])).1
  exact H.nonzero _ (mem_filter.mp v).1 w

theorem assign (H : Checks F label) : ∃ col : ι → α,
    ∀ i, q F i*F.c i = 2 → ∀ k ∈ F.p, F.A k i ≠ 0 → label k = col i := by
  suffices ∀ i, ∃ a : α, q F i*F.c i = 2 → ∀ k ∈ F.p, F.A k i ≠ 0 → label k = a by
    choose f hf using this
    exact ⟨f,hf⟩
  intro i
  by_cases w : q F i*F.c i = 2
  · have h : q F i*F.c i < 4 := by linarith
    have g := cardinal F i h
    rw [w] at g
    obtain ⟨a,b,n,t⟩ := card_eq_two.mp (show (supp F i).card = 2 by exact_mod_cast g)
    have l := small F label H i h
    rw [t,sum_pair n] at l
    have eq : label a = label b := add_right_cancel (l.trans (H.binary _).symm)
    refine ⟨label b,fun _ k hk nk => ?_⟩
    have e : k ∈ supp F i := mem_filter.mpr ⟨hk,nk⟩
    rw [t,mem_insert,mem_singleton] at e
    rcases e with rfl|rfl <;> simp [eq]
  exact ⟨0,fun e => (w e).elim⟩

variable [Fintype α] [DecidableEq α]

def edges := univ.filter fun i => q F i = 1 ∧ F.c i = 2

def optimum := (4:ℝ)^F.p.card / 4^pairs F label

theorem binaryBound (H : Checks F label) :
    optimum F label ≤ F.A.det^2 ∧
    (F.A.det^2 ≤ optimum F label →
      (edges F).card = 2*pairs F label ∧
      ∀ i, q F i = 0 ∨ q F i = 1 ∧ (F.c i = 2 ∨ F.c i = 4)) := by
  have sh := lengths F label H
  have priv := privateCoordinate F sh label
    (fun i h => small F label H i (by linarith [((tripleLive F i).mp h).2]))
    (distinct F label H)
  obtain ⟨col,loc⟩ := assign F label H
  obtain ⟨l,e⟩ := classification F (pairs F label) sh (rankMass F sh priv)
    (matching F label col loc)
  have cp : 0 < cost F 4 := div_pos (sq_pos_of_ne_zero (nonsingular F)) (by positivity)
  have t : -(2*(pairs F label:ℝ)*log 2) = log ((4:ℝ)^pairs F label)⁻¹ := by
    rw [log_inv,log_pow,show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    ring
  rw [t,log_le_log_iff (by positivity) cp] at l
  rw [t,log_le_log_iff cp (by positivity)] at e
  rw [cost,le_div_iff₀ (by positivity),mul_comm,← div_eq_mul_inv] at l
  rw [cost,div_le_iff₀ (by positivity),mul_comm,← div_eq_mul_inv] at e
  refine ⟨l,fun h => ?_⟩
  obtain ⟨full,r⟩ := e h
  refine ⟨?_,r⟩
  have g (i : ι) : good (q F i) (F.c i) =
      if q F i = 1 ∧ F.c i = 2 then (1:ℝ) else 0 := by
    rcases r i with z|⟨u,v|v⟩
    · norm_num [good,z]
    · norm_num [good,u,v]
    · norm_num [good,u,v]
  simp_rw [g,sum_boole] at full
  unfold edges
  exact_mod_cast full
end CodeLattices.Classification
