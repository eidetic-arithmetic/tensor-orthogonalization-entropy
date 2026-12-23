module

public import CodeLattices.Reduction
public import CodeLattices.Price
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! Sections 1 and 5. Using complementary entropy gives strict payment
for every omitted active column. This removes the modular equality case. -/
noncomputable section
namespace CodeLattices.Distance
open Real Finset Matrix

theorem logThree : 1 < log 3 := by
  have h := log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 5/6) (by norm_num)
  have l := log_lt_log (by norm_num : (0:ℝ) < (6/5)^6) (by norm_num : (6/5:ℝ)^6 < 3)
  rw [log_pow, show (6/5:ℝ) = (5/6:ℝ)⁻¹ by norm_num, log_inv] at l
  norm_num at l
  linarith

def rate (B q c : ℝ) := q * log (c/B) - (1-q) * log (1-q)

theorem entropy {q : ℝ} (_pq : 0 < q) (uq : q ≤ 1) :
    (1-q)*q ≤ -(1-q) * log (1-q) := by
  rcases uq.eq_or_lt with e|e
  · simp [e]
  have z := sub_pos.mpr e
  have h := log_le_sub_one_of_pos z
  nlinarith [mul_le_mul_of_nonneg_left h z.le]

theorem smallTail {q : ℝ} (pq : 0 < q) (uq : q < 1) :
    q/3 ≤ -(1-q) * log (1-q) ∨ 1-q ≤ -(1-q) * log (1-q) := by
  by_cases h : 1/3 ≤ 1-q
  · exact Or.inl (le_trans (by nlinarith) (entropy pq uq.le))
  · right
    have z := sub_pos.mpr uq
    have l := log_le_log z (le_of_not_ge h)
    rw [one_div,log_inv] at l
    nlinarith [mul_le_mul_of_nonneg_left (show log (1-q) ≤ -1 by linarith [logThree]) z.le]

theorem logBudget {B : ℝ} (hb : 4 ≤ B) :
    0 < log (B/(B-1)) ∧ log (B/(B-1)) < 1/(B-1) := by
  have h : 1 < B/(B-1) := (one_lt_div (by linarith : 0 < B-1)).mpr (by linarith)
  refine ⟨log_pos h, ?_⟩
  convert log_lt_sub_one_of_pos (zero_lt_one.trans h) h.ne' using 1
  have w : 0 < B-1 := by linarith
  field_simp
  ring

theorem omitted {B q c : ℝ} (hb : 4 ≤ B) (pq : 0 < q) (uq : q ≤ 1)
    (outside : B+2 ≤ c ∨ (B ≤ c ∧ 1 ≤ (1-q)*c ∧ (q*c = B-1 ∨ B ≤ q*c))) :
    q * log (B/(B-1)) < rate B q c := by
  have b : 0 < B := by linarith
  have w : 0 < B-1 := by linarith
  have e := entropy pq uq
  unfold rate
  rcases outside with long|⟨bc,h,a⟩
  · have h₁ : B/(B-1) < c/B := by
      rw [div_lt_div_iff₀ w b]
      nlinarith [mul_le_mul_of_nonneg_right long w.le]
    have h₂ := mul_lt_mul_of_pos_left (log_lt_log (div_pos b w) h₁) pq
    nlinarith [mul_nonneg (sub_nonneg.mpr uq) pq.le]
  have pc : 0 < c := by linarith
  have hq : q < 1 := by
    by_contra! nh
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr nh) pc.le]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left (logBudget hb).2 pq) ?_
  rcases a with a|a
  · have l := mul_nonneg pq.le (log_nonneg ((one_le_div b).mpr bc))
    have h₁ : q * (1/(B-1)) ≤ 1-q := by
      rw [← mul_div_assoc,mul_one,div_le_iff₀ w,← a]
      nlinarith [mul_le_mul_of_nonneg_left h pq.le]
    rcases smallTail pq hq with t|t
    · have h₂ : 1/(B-1) ≤ 1/3 := by
        rw [div_le_div_iff₀ w (by norm_num : (0:ℝ)<3)]; linarith
      linarith [mul_le_mul_of_nonneg_left h₂ pq.le]
    · linarith
  · have h₁ : B+1 ≤ c := by nlinarith
    have l := log_le_sub_one_of_pos (div_pos b pc)
    rw [show B/c = (c/B)⁻¹ by rw [inv_div], log_inv] at l
    rw [inv_div] at l
    have h₂ : 1/(B-1) ≤ 1-B/c+(1-q) := by
      have hc : 1/c ≤ 1-q := (div_le_iff₀ pc).mpr h
      refine le_trans (b := 1-B/c+1/c) ?_ (by linarith)
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ B-2 by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h₂ pq.le, mul_le_mul_of_nonneg_left l pq.le]

theorem kept {B q c : ℝ} (hb : 4 ≤ B) (pq : 0 < q) (uq : q ≤ 1)
    (bc : B ≤ c) : 0 ≤ rate B q c ∧ (rate B q c = 0 → q = 1 ∧ c = B) := by
  have b : 0 < B := by linarith
  have h := entropy pq uq
  have w := mul_nonneg (sub_nonneg.mpr uq) pq.le
  have l := log_nonneg ((one_le_div b).mpr bc)
  have v := mul_nonneg pq.le l
  unfold rate
  constructor
  · linarith
  intro z
  constructor
  · by_contra ne
    linarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne uq ne)) pq]
  · by_contra ne
    have p := log_pos ((one_lt_div b).mpr (lt_of_le_of_ne bc (Ne.symm ne)))
    linarith [mul_pos pq p]

theorem short {B q c : ℝ} (hb : 4 ≤ B) (pq : 0 < q) (uq : q ≤ 1)
    (bc : B-1 ≤ c) : -log (B/(B-1)) ≤ rate B q c := by
  have b : 0 < B := by linarith
  have h := entropy pq uq
  have w := mul_nonneg (sub_nonneg.mpr uq) pq.le
  have l := log_le_log (div_pos (by linarith : 0 < B-1) b)
    (div_le_div_of_nonneg_right bc b.le)
  rw [show (B-1)/B = (B/(B-1))⁻¹ by rw [inv_div], log_inv] at l
  unfold rate
  linarith [mul_le_mul_of_nonneg_left l pq.le,
    mul_nonneg (sub_nonneg.mpr uq) (logBudget hb).1.le]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The three finite sets are disjoint by construction. The bound on their
combined cost only needs the numeric inequality on the omitted mass. -/
theorem rigidity (B : ℝ) (hb : 4 ≤ B) (q c : ι → ℝ)
    (pq : ∀ i, 0 < q i) (uq : ∀ i, q i ≤ 1)
    (S K O : Finset ι)
    (hs : ∀ i ∈ S, B-1 ≤ c i)
    (hk : ∀ i ∈ K, B ≤ c i)
    (ho : ∀ i ∈ O, B+2 ≤ c i ∨ (B ≤ c i ∧ 1 ≤ (1-q i)*c i ∧
      (q i*c i = B-1 ∨ B ≤ q i*c i)))
    (mass : (S.card : ℝ) ≤ ∑ i ∈ O, q i)
    (cheap : (∑ i ∈ S, rate B (q i) (c i)) + (∑ i ∈ K, rate B (q i) (c i)) +
      (∑ i ∈ O, rate B (q i) (c i)) ≤ 0) :
    S = ∅ ∧ O = ∅ ∧ ∀ i ∈ K, q i = 1 ∧ c i = B := by
  have s := sum_le_sum (s := S) fun i h => short hb (pq i) (uq i) (hs i h)
  rw [sum_const,nsmul_eq_mul] at s
  have k := fun i hi => (kept hb (pq i) (uq i) (hk i hi)).1
  have ko := sum_nonneg k
  have o : O = ∅ := by
    by_contra hn
    have g := sum_lt_sum_of_nonempty (nonempty_iff_ne_empty.mpr hn)
      fun i hi => omitted hb (pq i) (uq i) (ho i hi)
    rw [← sum_mul] at g
    linarith [mul_le_mul_of_nonneg_right mass (logBudget hb).1.le]
  rw [o,sum_empty] at mass cheap
  have ss : S = ∅ := by
    have hc : S.card ≤ 0 := by exact_mod_cast mass
    exact card_eq_zero.mp (by omega)
  rw [ss,sum_empty] at cheap
  refine ⟨ss,o,fun i hi => (kept hb (pq i) (uq i) (hk i hi)).2 ?_⟩
  exact le_antisymm ((single_le_sum k hi).trans (by linarith)) (k i hi)

/-- At or below the benchmark, each basis product is bounded by its probability.
Complementary Hadamard then gives a nonpositive sum of rates. -/
theorem complementary {Ω : Type} [Fintype Ω] (B : ℝ) (hb : 0 < B)
    (q c : ι → ℝ) (pc : ∀ i, 0 < c i)
    (J : Ω → Finset ι) (P : Ω → ℝ) (norm : ∑ j, P j = 1)
    (marginal : ∀ i, (∑ j, if i ∈ J j then P j else 0) = q i)
    (minor : ∀ j, ∏ i ∈ J j, c i/B ≤ P j)
    (had : ∀ j, P j ≤ ∏ i ∈ (J j)ᶜ, (1-q i)) :
    ∑ i, rate B (q i) (c i) ≤ 0 := by
  have other (i : ι) : (∑ j, if i ∈ (J j)ᶜ then P j else 0) = 1-q i := by
    rw [← norm, ← marginal, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : i ∈ J j <;> simp [h]
  simp only [rate, sum_sub_distrib]
  rw [sub_nonpos,← Price.average J P q (fun i => log (c i/B)) marginal,
    ← Price.average (fun j => (J j)ᶜ) P (fun i => 1-q i) (fun i => log (1-q i)) other]
  apply sum_le_sum
  intro j _
  have p : 0 < ∏ i ∈ J j, c i/B := prod_pos fun i _ => div_pos (pc i) hb
  have h := (minor j).trans (had j)
  apply mul_le_mul_of_nonneg_left _ (p.le.trans (minor j))
  have a := log_le_log p h
  rwa [Real.log_prod (prod_ne_zero_iff.mp p.ne'),
       Real.log_prod (prod_ne_zero_iff.mp (p.trans_le h).ne')] at a

variable {n : Type} [Fintype n] [DecidableEq n]
omit [DecidableEq n] in
/-- A private nonzero coordinate per column supplies a left inverse.
In particular disjoint signed triples have full Gram rank modulo three. -/
theorem privateGram {m : Type} [Fintype m] [DecidableEq m]
    {F : Type} [Field F] (A : Matrix n m F) (row : m → n)
    (nz : ∀ i, A (row i) i ≠ 0)
    (other : ∀ i j, i ≠ j → A (row i) j = 0) :
    (A * Aᵀ).rank = Fintype.card m := by
  classical
  let L : Matrix m n F := Matrix.of fun i j =>
    if j = row i then (A (row i) i)⁻¹ else 0
  have left : L * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [L, of_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    by_cases h : i = j
    · subst j; simp [nz i]
    · simp [h,other i j h]
  apply Reduction.gramRank
  have l := Matrix.rank_mul_le_right L A
  rw [left,Matrix.rank_one] at l
  exact le_antisymm A.rank_le_card_width l


omit [DecidableEq n] in
theorem massFromRank (q : ι → ℝ) (uq : ∀ i, q i ≤ 1)
    (total : ∑ i, q i = Fintype.card n) (S K : Finset ι)
    (R : Matrix n n ℚ) (X : Matrix n ↥(S ∪ K : Finset ι) ℚ)
    (full : X.rank = (S ∪ K).card) (kill : R * X = 0)
    (residual : S.card ≤ R.rank) :
    (S.card : ℝ) ≤ ∑ i ∈ (S ∪ K)ᶜ, q i := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero kill
  rw [full] at h
  have bound : (S.card : ℝ) + (S ∪ K).card ≤ Fintype.card n := by
    exact_mod_cast (show S.card + (S ∪ K).card ≤ Fintype.card n by omega)
  have pay := sum_le_card_nsmul (S ∪ K) q 1 (fun i _ => uq i)
  rw [nsmul_eq_mul,mul_one] at pay
  linarith [sum_compl_add_sum (S ∪ K) q]

/-- The distance-three criterion in normalized frame coordinates.
The integer numerator W is the triple Gram sum. The two other lengths
are four and five. Private coordinates witness the disjoint triples. -/
theorem distanceThree {Ω : Type} [Fintype Ω] (q c : ι → ℝ)
    (pq : ∀ i, 0 < q i) (uq : ∀ i, q i ≤ 1) (pc : ∀ i, 0 < c i)
    (total : ∑ i, q i = Fintype.card n)
    (S K : Finset ι) (disj : Disjoint S K)
    (hs : ∀ i ∈ S, 3 ≤ c i) (hk : ∀ i ∈ K, 4 ≤ c i)
    (ho : ∀ i ∈ (S ∪ K)ᶜ, 6 ≤ c i ∨ (4 ≤ c i ∧ 1 ≤ (1-q i)*c i ∧
      (q i*c i = 3 ∨ 4 ≤ q i*c i)))
    (J : Ω → Finset ι) (P : Ω → ℝ) (norm : ∑ j, P j = 1)
    (marginal : ∀ i, (∑ j, if i ∈ J j then P j else 0) = q i)
    (minor : ∀ j, ∏ i ∈ J j, c i/4 ≤ P j)
    (had : ∀ j, P j ≤ ∏ i ∈ (J j)ᶜ, (1-q i))
    (R : Matrix n n ℚ) (X : Matrix n ↥(S ∪ K : Finset ι) ℚ)
    (full : X.rank = (S ∪ K).card) (kill : R * X = 0)
    (W : Matrix n n ℤ) (Y : ℕ → Matrix n n ℤ)
    (hR : R = 1 - (3:ℚ)⁻¹ • Reduction.castTo ℚ W -
      ∑ b ∈ ({4,5} : Finset ℕ), (b : ℚ)⁻¹ • Reduction.castTo ℚ (Y b))
    (T : Matrix n ↥S (ZMod 3)) (row : ↥S → n)
    (nz : ∀ i, T (row i) i ≠ 0) (other : ∀ i j, i ≠ j → T (row i) j = 0)
    (hw : Reduction.castTo (ZMod 3) W = T * Tᵀ) :
    ∀ i, q i = 1 ∧ c i = 4 := by
  have m : multiplicity 3 (3:ℕ) = 1 := Nat.Prime.multiplicity_self
  have v (b : ℕ) (hb : b ∈ ({4,5} : Finset ℕ)) :
      b ≠ 0 ∧ multiplicity 3 b < multiplicity 3 (3:ℕ) := by
    have h : ¬ 3 ∣ b := by simp at hb; rcases hb with rfl|rfl <;> decide
    rw [multiplicity_eq_zero_of_not_dvd h,m]
    exact ⟨fun e => h (by rw [e]; exact dvd_zero _), by decide⟩
  have bound := Reduction.leftover (a := 3) (p := 3) (by decide) (by omega) W _ Y v R hR
  rw [hw,privateGram T row nz other, Fintype.card_coe] at bound
  have mass := massFromRank q uq total S K R X full kill bound
  have cheap := complementary 4 (by norm_num) q c pc J P norm marginal minor had
  rw [← sum_compl_add_sum (S ∪ K),sum_union disj,add_comm] at cheap
  obtain ⟨s,o,k⟩ := rigidity 4 le_rfl q c pq uq S K (S ∪ K)ᶜ
    (by norm_num; exact hs) hk (by intro i hi; norm_num; exact ho i hi) mass cheap
  intro i
  apply k
  by_contra h
  have u : i ∈ (S ∪ K)ᶜ := by simp [s,h]
  rw [o] at u
  exact notMem_empty i u
end CodeLattices.Distance
