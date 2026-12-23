module

public import CodeLattices.Three
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section
namespace CodeLattices.Enclosures
open Real Finset

def series (x : ℚ) : ℚ :=
  2 * ∑ i ∈ range 13, ((x-1)/(x+1))^(2*i+1) / (2*i+1:ℚ)

/-- The factor-of-two reduction count is a certificate input. -/
def lower (x : ℚ) (n : ℕ) := series (x/2^n) + n * series 2

theorem seriesBound (x : ℚ) (h : 1 ≤ x) : (series x:ℝ) ≤ log x := by
  have t : (1:ℝ) ≤ x := by exact_mod_cast h
  have p : 0 < (x:ℝ)+1 := by linarith
  have g := sum_range_le_log_div (div_nonneg (sub_nonneg.mpr t) p.le)
    ((div_lt_one p).mpr (by linarith)) 13
  rw [show (1+((x:ℝ)-1)/(x+1))/(1-((x:ℝ)-1)/(x+1)) = x by
    have r : 0 < 1-((x:ℝ)-1)/(x+1) := sub_pos.mpr ((div_lt_one p).mpr (by linarith))
    rw [div_eq_iff r.ne']; field_simp; ring] at g
  unfold series
  push_cast
  linarith

theorem lowerBound (x : ℚ) (n : ℕ) (h : 2^n ≤ x) : (lower x n:ℝ) ≤ log x := by
  have p : 0 < x := lt_of_lt_of_le (by positivity) h
  have g := seriesBound (x/2^n) ((one_le_div (by positivity)).mpr h)
  push_cast at g
  rw [log_div (by positivity) (by positivity),log_pow] at g
  have w := seriesBound 2 (by norm_num)
  push_cast at w
  unfold lower
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
  linarith [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) n)]

def bill (x : ℚ) (n : ℕ) := x * lower (1/x) n

theorem endpoint (x : ℚ) (n : ℕ) (p : 0 < x) (h : 2^n ≤ 1/x) :
    (bill x n:ℝ) ≤ -(x:ℝ)*log x := by
  have u := lowerBound (1/x) n h
  rw [Rat.cast_div,Rat.cast_one,one_div (x:ℝ),log_inv] at u
  rw [bill,Rat.cast_mul,neg_mul,← mul_neg]
  exact mul_le_mul_of_nonneg_left u (by positivity)

theorem central {l r : ℚ} {n m : ℕ} {x : ℝ} (p : 0 < l)
    (a : 2^n ≤ 1/l) (b : 2^m ≤ 1/r) (u : l ≤ x) (v : x ≤ r) :
    (↑(min (bill l n) (bill r m)):ℝ) ≤ x * log (1/x) := by
  have pl : (0:ℝ) < l := by exact_mod_cast p
  have pr : (0:ℚ) < r := by exact_mod_cast ((pl.trans_le u).trans_le v)
  rw [one_div,log_inv,mul_neg,← neg_mul,Rat.cast_min]
  by_contra! h
  exact (Funding.endpoints pl u v
    ((h.trans_le (min_le_left _ _)).trans_le (endpoint l n p a))
    ((h.trans_le (min_le_right _ _)).trans_le (endpoint r m pr b))).false

theorem large {x c : ℝ} (l : 5/6 ≤ x) (h : x ≤ 1) (w : 0.991 ≤ c) :
    5*(1-x)/6 ≤ x*log (1/x)*c := by
  have p : 0 < x := by linarith
  have t : 0 ≤ (1-x)/(1+x) := div_nonneg (by linarith) (by positivity)
  have g := sum_range_le_log_div t ((div_lt_one (by positivity)).mpr (by linarith)) 1
  rw [show (1+(1-x)/(1+x))/(1-(1-x)/(1+x)) = 1/x by
    have r : 0 < 1-(1-x)/(1+x) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
    rw [div_eq_iff r.ne']; field_simp; ring] at g
  norm_num at g
  rw [← mul_neg,← log_inv,← one_div] at g
  have e := (div_le_iff₀ (by positivity : 0 < 1+x)).mp g
  have y := log_nonneg ((one_le_div p).mpr h)
  apply le_trans _ (mul_le_mul_of_nonneg_left w (mul_nonneg p.le y))
  nlinarith [mul_le_mul_of_nonneg_right l y]

theorem small {x t : ℝ} (p : 0 < x) (h : x ≤ t) :
    log (1/t)*x ≤ x*log (1/x) := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (log_le_log (by have := p.trans_le h; positivity) (one_div_le_one_div_of_le p h)) p.le

theorem shrink {x u t D : ℝ} (p : 0 < u) (h : x ≤ t) (cap : t ≤ 1/10)
    (e : x*log (1/x) ≤ D) (test : D < u*log (1/u)) : x < u := by
  by_contra! a
  have px := p.trans_le a
  have g := log_le_sub_one_of_pos (div_pos px p)
  rw [log_div px.ne' p.ne'] at g
  have r := mul_le_mul_of_nonneg_left g p.le
  rw [mul_sub u _ 1,mul_div_cancel₀ _ p.ne'] at r
  have q := log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
  have v := log_le_log px (by linarith : x ≤ (1/2:ℝ)^2)
  rw [log_pow] at v
  norm_num only [Nat.cast_ofNat] at v
  rw [one_div,log_inv] at e test
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ -log x-1 by linarith)]

theorem farEnergy {x k : ℝ} (l : 5/6 ≤ x) (h : x ≤ 1) :
    (k*x-k)^2/x ≤ k^2*((1-x)/5) := by
  rw [div_le_iff₀ (by linarith : 0 < x)]
  have g : (1-x)^2 ≤ (1-x)/5*x := by nlinarith
  linarith [mul_le_mul_of_nonneg_left g (sq_nonneg k)]

def energy (x : ℚ) (k m : ℤ) := ((k:ℚ)*x-m)^2/x

theorem centralEnergy {l r : ℚ} {x : ℝ} (p : 0 < l) (u : l ≤ x) (v : x ≤ r)
    (k m : ℤ) : RowTests.energyAt k x m ≤ (↑(max (energy l k m) (energy r k m)):ℝ) := by
  have pl : (0:ℝ) < l := by exact_mod_cast p
  have pr := (pl.trans_le u).trans_le v
  unfold energy RowTests.energyAt
  push_cast
  rcases (u.trans v).eq_or_lt with e|e
  · rw [show x = (l:ℝ) by linarith]
    exact le_max_left _ _
  let t := ((r:ℝ)-x)/(r-l)
  have pt : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have w : t ≤ 1 := (div_le_one (by linarith : 0 < (r:ℝ)-l)).mpr (by linarith)
  have g := Intervals.convexEnergy (m := m) (k := k) pl pr pt w
  have a : t*l+(1-t)*r = x := by
    unfold t
    have := sub_pos.mpr e
    field_simp
    ring
  rw [a] at g
  apply g.trans
  generalize ((k:ℝ)*l-m)^2/(l:ℝ) = A
  generalize ((k:ℝ)*r-m)^2/(r:ℝ) = B
  linarith [mul_le_mul_of_nonneg_left (le_max_left A B) pt,
    mul_le_mul_of_nonneg_left (le_max_right A B) (sub_nonneg.mpr w)]
end CodeLattices.Enclosures
