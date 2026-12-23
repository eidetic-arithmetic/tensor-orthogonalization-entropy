module

public import CodeLattices.Splitting

@[expose] public section
noncomputable section
namespace CodeLattices.Binary
open Real Finset Distribution Distance
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A lower secant estimate obtained by taking two square roots. -/
theorem secant {q a r : ℝ} (pq : 0 < q) (pa : 0 < a) (pr : 0 < r)
    (ha : a^4 ≤ 1-q) (hr : r*(1+a+a^2+a^3) ≤ 4*a^4) :
    q*r ≤ -(1-q)*log (1-q) := by
  let t := √√(1-q)
  have z := lt_of_lt_of_le (pow_pos pa 4) ha
  have t2 : t^2 = √(1-q) := sq_sqrt (by positivity)
  have t4 : t^4 = 1-q := by rw [show 4=2*2 by decide,pow_mul,t2,sq_sqrt z.le]
  have pt : 0 < t := by unfold t; positivity
  have lt : t < 1 := by
    by_contra! h
    linarith [one_le_pow₀ h (n := 4)]
  have l : a ≤ t := by
    by_contra! h
    linarith [pow_lt_pow_left₀ h pt.le (by decide : (4:ℕ) ≠ 0)]
  have g : r*(1+t+t^2+t^3) ≤ 4*t^4 := by
    have h : (1+t+t^2+t^3)/t^4 ≤ (1+a+a^2+a^3)/a^4 := by
      have eq (s : ℝ) (hs : 0 < s) :
          (1+s+s^2+s^3)/s^4 = 1/s^4+1/s^3+1/s^2+1/s := by field_simp
      rw [eq t pt,eq a pa]
      exact add_le_add (add_le_add (add_le_add
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ pa.le l 4))
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ pa.le l 3)))
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ pa.le l 2)))
        (one_div_le_one_div_of_le pa l)
    apply (div_le_iff₀ (pow_pos pt 4)).mp
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left h pr.le).trans (by
      rw [← mul_div_assoc]; exact (div_le_iff₀ (pow_pos pa 4)).mpr hr)
  have e := log_le_sub_one_of_pos pt
  rw [← t4,log_pow]
  norm_num
  have h := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr lt.le)
  have k := mul_le_mul_of_nonneg_left e (pow_nonneg pt.le 4)
  linear_combination h + 4*k + r*t4

theorem payment {q c a r : ℝ} (p : 0 < q) (pa : 0 < a) (pr : 0 < r)
    (ha : a^4 ≤ 1-q) (hr : r*(1+a+a^2+a^3) ≤ 4*a^4)
    (_pc : 0 < c) (l : log (4/c) < r) :
    0 < rate 4 q c := by
  rw [show 4/c = (c/4)⁻¹ by rw [inv_div],log_inv] at l
  unfold rate
  linarith [mul_lt_mul_of_pos_left l p,secant p pa pr ha hr]

theorem cheapPair {q c : ℝ} (p : 0 < q) (w : q*c = 2) (long : 11/4 ≤ c) :
    0 < rate 4 q c := by
  apply payment (a := 18/25) (r := 2/5) p (by norm_num) (by norm_num) _
    (by norm_num) (by linarith)
  · have h : 4/c < (21/20:ℝ)^8 := by rw [div_lt_iff₀ (by linarith : 0<c)]; linarith
    have e := log_lt_log (div_pos (by norm_num) (by linarith) : 0 < 4/c) h
    rw [log_pow] at e
    norm_num at e
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<21/20)]
  · nlinarith

theorem longPair {q c : ℝ} (p : 0 < q) (w : q*c = 2) (long : 10/3 ≤ c) :
    q*log (4/3) < rate 4 q c := by
  have h : (4/3)*(4/c) < (21/20:ℝ)^10 := by
    rw [← mul_div_assoc,div_lt_iff₀ (by linarith : 0<c)]; linarith
  have pc : 0 < c := by linarith
  have e := log_lt_log (by positivity) h
  rw [log_pow,log_mul (by norm_num) (by positivity),
    show 4/c = (c/4)⁻¹ by rw [inv_div],log_inv] at e
  norm_num at e
  have l : log (4/3)-log (c/4) < 1/2 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<21/20)]
  have t := secant (a := 79/100) (r := 1/2) p (by norm_num) (by norm_num)
    (by nlinarith) (by norm_num)
  unfold rate
  linarith [mul_lt_mul_of_pos_left l p]

theorem goodPair {q c : ℝ} (p : 0 < q) (u : q ≤ 1) (w : q*c = 2) (_pc : 0 < c) :
    -(q*log 2) ≤ rate 4 q c ∧ (rate 4 q c = -(q*log 2) → q = 1 ∧ c = 2) := by
  have g : 2 ≤ c := by nlinarith
  have e := log_le_log (by norm_num : (0:ℝ)<2⁻¹) (show (2:ℝ)⁻¹ ≤ c/4 by linarith)
  rw [log_inv] at e
  have h := mul_le_mul_of_nonneg_left e p.le
  have t := entropy p u
  unfold rate
  constructor
  · nlinarith
  intro z
  have v : q = 1 := by
    by_contra n
    linarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne u n)) p]
  rw [v,one_mul] at w
  exact ⟨v,w⟩

theorem budget : 2*log (4/3) < log 2 := by
  have h := log_lt_log (by norm_num : (0:ℝ)<(4/3)^2) (by norm_num : (4/3:ℝ)^2<2)
  rw [log_pow] at h
  norm_num at h
  exact h

/-- A pair with helper cost below 3/4 is retained. A pair in the
intermediate range can use the matching budget but earns no rank credit. -/
def good (q c : ℝ) := if q*c = 2 ∧ c < 11/4 then q else 0
def middle (q c : ℝ) := if q*c = 2 ∧ 11/4 ≤ c ∧ c < 10/3 then q else 0
def triple (q c : ℝ) := if q*c = 3 ∧ c < 4 then (1:ℝ) else 0
def rest (q c : ℝ) := if q*c = 2 ∧ 11/4 ≤ c ∨
  q*c = 3 ∧ 4 ≤ c ∨ 4 ≤ q*c ∧ (6 ≤ c ∨ 1 ≤ (1-q)*c) then q else 0
def charge (q c : ℝ) := -(good q c*log 2) +
  (rest q c-middle q c-triple q c)*log (4/3)
def rigid (q c : ℝ) := q = 0 ∨ (q = 1 ∧ (c = 2 ∨ c = 4)) ∨ triple q c = 1

theorem account {q c : ℝ} (p : 0 ≤ q) (u : q ≤ 1) (pc : 0 < c)
    (shape : q = 0 ∨ q*c = 2 ∨ q*c = 3 ∨ 4 ≤ q*c) :
    charge q c ≤ rate 4 q c ∧
    (charge q c = rate 4 q c → rest q c = 0 ∧ rigid q c) := by
  rcases p.eq_or_lt with z|pq
  · norm_num [charge,good,rest,middle,triple,rigid,rate,← z]
  rcases shape.resolve_left pq.ne' with w|w|w
  · have n : ¬(q*c = 3) := by linarith
    have m : ¬(4 ≤ q*c) := by linarith
    by_cases h : c < 11/4
    · have g := goodPair pq u w pc
      norm_num [charge,rest,good,middle,triple,rigid,h,not_le.mpr h,w]
      exact ⟨by linarith [g.1],fun e => Or.inr ⟨(g.2 (by linarith)).1,Or.inl (g.2 (by linarith)).2⟩⟩
    have l := le_of_not_gt h
    by_cases r : c < 10/3
    · have t := cheapPair pq w l
      norm_num [charge,rest,good,middle,triple,rigid,w,h,l,r,t.le,t.ne]
    have t := longPair pq w (le_of_not_gt r)
    norm_num [charge,rest,good,middle,triple,rigid,w,h,l,r,t.le,t.ne]
  · by_cases h : c < 4
    · have l : 3 ≤ c := by nlinarith
      have t := short (B := 4) le_rfl pq u (by norm_num; exact l)
      norm_num [charge,rest,good,middle,triple,rigid,w,h,not_le.mpr h]
      norm_num at t
      exact t
    have l := le_of_not_gt h
    have t := omitted (B := 4) le_rfl pq u
      (Or.inr ⟨l,by nlinarith,Or.inl (by norm_num; exact w)⟩)
    norm_num at t
    norm_num [charge,rest,good,middle,triple,rigid,w,h,l,t.le,t.ne]
  have n : q*c ≠ 2 := by linarith
  have m : q*c ≠ 3 := by linarith
  have l : 4 ≤ c := by nlinarith
  by_cases h : 6 ≤ c ∨ 1 ≤ (1-q)*c
  · have t := omitted (B := 4) le_rfl pq u (by
      rcases h with e|e
      · left; norm_num; exact e
      · exact Or.inr ⟨l,e,Or.inr w⟩)
    norm_num at t
    norm_num [charge,rest,good,middle,triple,rigid,n,m,w,h,t.le,t.ne]
  have t := kept (B := 4) le_rfl pq u l
  simp [charge,rest,good,middle,triple,rigid,n,m,w,h]
  exact ⟨t.1,fun e => Or.inr ⟨(t.2 e.symm).1,Or.inr (t.2 e.symm).2⟩⟩

theorem classification (F : Frame ι) (M : ℕ)
    (shape : ∀ i, q F i = 0 ∨ q F i*F.c i = 2 ∨ q F i*F.c i = 3 ∨ 4 ≤ q F i*F.c i)
    (rank : ∑ i, triple (q F i) (F.c i) ≤ ∑ i, rest (q F i) (F.c i))
    (matching : ∑ i, middle (q F i) (F.c i) ≤
      2*(2*(M:ℝ)-∑ i, good (q F i) (F.c i))) :
    -(2*(M:ℝ)*log 2) ≤ log (cost F 4) ∧
    (log (cost F 4) ≤ -(2*(M:ℝ)*log 2) →
      (∑ i, good (q F i) (F.c i)) = 2*(M:ℝ) ∧
      ∀ i, q F i = 0 ∨ q F i = 1 ∧ (F.c i = 2 ∨ F.c i = 4)) := by
  have acc (i : ι) := account (rangeQ F i).1 (rangeQ F i).2 (F.pos i) (shape i)
  have l := sum_le_sum (s := univ) fun i _ => (acc i).1
  have e := complementaryPrice F (by norm_num : (0:ℝ)<4)
  have b := log_pos (by norm_num : (1:ℝ)<4/3)
  have a := mul_le_mul_of_nonneg_right rank b.le
  have d := mul_le_mul_of_nonneg_right matching b.le
  have m : 0 ≤ ∑ i, middle (q F i) (F.c i) := by
    apply sum_nonneg
    intro i _
    unfold middle
    split
    · exact (rangeQ F i).1
    · exact le_rfl
  have g : 0 ≤ 2*(M:ℝ) - ∑ i, good (q F i) (F.c i) := by linarith
  have w := mul_le_mul_of_nonneg_left budget.le g
  have z : -(2*(M:ℝ)*log 2) ≤ ∑ i, charge (q F i) (F.c i) := by
    simp only [charge,sum_add_distrib,sum_neg_distrib,← sum_mul,sum_sub_distrib]
    linarith
  refine ⟨z.trans (l.trans e),fun h => ?_⟩
  have full : (∑ i, good (q F i) (F.c i)) = 2*(M:ℝ) := by
    by_contra ne
    have t := mul_lt_mul_of_pos_left budget (lt_of_le_of_ne g (sub_ne_zero.mpr (Ne.symm ne)).symm)
    simp only [charge,sum_add_distrib,sum_neg_distrib,← sum_mul,sum_sub_distrib] at l
    linarith
  have eq := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => (acc i).1)).mp
    (le_antisymm l (e.trans (h.trans z)))
  have result (i : ι) := (acc i).2 (eq i (mem_univ i))
  have r (i : ι) := (result i).1
  simp only [r,sum_const_zero] at rank
  have nn (i : ι) (_ : i ∈ univ) : 0 ≤ triple (q F i) (F.c i) := by
    unfold triple; split <;> norm_num
  refine ⟨full,fun i => ?_⟩
  rcases (result i).2 with f|f|f
  · exact Or.inl f
  · exact Or.inr f
  · linarith [single_le_sum nn (mem_univ i)]
end CodeLattices.Binary
