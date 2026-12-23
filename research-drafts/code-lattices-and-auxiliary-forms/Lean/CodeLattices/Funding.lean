module

public import CodeLattices.Vanishing

@[expose] public section
noncomputable section
namespace CodeLattices.Funding
open Real Finset Distribution Geometry Rounding RowTests Distance
theorem slope {B c : ℝ} (b : 4 ≤ B) (l : B-1 ≤ c) (u : c ≤ B) :
    log (B/c) ≤ (B-c)*log (B/(B-1)) := by
  have pb : 0 < B := by linarith
  have pc : 0 < c := by linarith
  have pw : 0 < B-1 := by linarith
  have g := log_le_sub_one_of_pos (div_pos pw pc)
  have h := log_le_sub_one_of_pos (div_pos pb pc)
  rw [log_div pw.ne' pc.ne'] at g
  rw [log_div pb.ne' pc.ne'] at h ⊢
  rw [log_div pb.ne' pw.ne']
  have e : (B-c)*((B-1)/c-1)+(c-(B-1))*(B/c-1) = 0 := by field_simp; ring
  linarith [mul_le_mul_of_nonneg_left g (sub_nonneg.mpr u),
    mul_le_mul_of_nonneg_left h (sub_nonneg.mpr l)]

theorem entropyLine {a z : ℝ} (pa : 0 < a) (pz : 0 < z) :
    a*log z ≤ a*log a + z-a := by
  have h := log_le_sub_one_of_pos (div_pos pz pa)
  rw [log_div pz.ne' pa.ne'] at h
  have t := mul_le_mul_of_nonneg_left h pa.le
  rw [mul_sub a _ 1,mul_div_cancel₀ _ pa.ne'] at t
  linarith

theorem endpoints {a b z r : ℝ} (pa : 0 < a) (l : a ≤ z) (h : z ≤ b)
    (left : r < -a*log a) (right : r < -b*log b) : r < -z*log z := by
  rcases l.eq_or_lt with e|e
  · rwa [← e]
  have pz := pa.trans_le l
  have g := entropyLine pa pz
  have t := entropyLine (pz.trans_le h) pz
  by_contra! n
  have s := mul_le_mul_of_nonneg_left (show a*log z ≤ -r+z-a by linarith)
    (sub_nonneg.mpr h)
  have u := mul_lt_mul_of_pos_left (show b*log z < -r+z-b by linarith)
    (sub_pos.mpr e)
  have v := mul_le_mul_of_nonneg_left n (sub_nonneg.mpr (l.trans h))
  linarith

/-- Use the helper threshold 2/7. The resulting common lower endpoint
is 2/(7B) for both short and exceptional columns. -/
theorem fund {B z : ℝ} (hb : 16 ≤ B) (l : 2/(7*B) ≤ z)
    (u : z ≤ 1-5/64) : log (B/(B-1)) < -z*log z := by
  have b : 0 < B := by linarith
  have w : 0 < B-1 := by linarith
  refine (logBudget (by linarith : 4 ≤ B)).2.trans (endpoints (by positivity) l u ?_ ?_)
  · have e := log_lt_log (by norm_num : (0:ℝ)<(20/19)^76)
      (by norm_num : (20/19:ℝ)^76<56)
    rw [log_pow,show (20/19:ℝ) = (19/20:ℝ)⁻¹ by norm_num,log_inv] at e
    norm_num at e
    have g := log_le_log (by norm_num : (0:ℝ)<56) (show 56 ≤ 7*B/2 by linarith)
    rw [show 2/(7*B) = (7*B/2)⁻¹ by rw [inv_div],log_inv,inv_div]
    have v : 19/5 < log (7*B/2) := by
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<19/20)]
    field_simp
    rw [mul_comm B (7:ℝ)]
    nlinarith [mul_lt_mul_of_pos_left v w]
  have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1-5/64)
  have l : 1/(B-1) ≤ 1/15 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Frame ι) (B : ℤ)
def X := (shorts F B).filter fun i => (1-q F i)*F.c i < 2/7
def J := univ.filter fun i => 0 < q F i ∧ B ≤ F.c i ∧
  F.c i ≤ 12*B ∧ 7/2 < (1-q F i)*F.c i
def fees := (shorts F B \ X F B) ∪ J F B
def ent (i : ι) := -(1-q F i)*log (1-q F i)
def income (j : ι) := ∑ i ∈ longs F B, F.A j i ^ 2 / F.c i * log (F.c i / B)
def multi (j : ι) := ∑ i ∈ X F B, F.A j i ^ 2/F.c i
def price (B : ℤ) := log ((B:ℝ)/(B-1))

theorem gap (mn : minimum F B) (hb : 16 ≤ B) (i : ι) (hi : i ∈ fees F B) :
    price B < ent F i := by
  have b : (16:ℝ) ≤ B := by exact_mod_cast hb
  have p : 0 < (B:ℝ) := by linarith
  have u := (rangeQ F i).2
  have pc := F.pos i
  apply fund b
  · rw [div_le_iff₀ (by positivity)]
    rcases mem_union.mp hi with h|h
    · obtain ⟨s,n⟩ := mem_sdiff.mp h
      have w : 2/7 ≤ (1-q F i)*F.c i :=
        le_of_not_gt fun t => n (mem_filter.mpr ⟨s,t⟩)
      nlinarith [(mem_filter.mp s).2.2]
    obtain ⟨_,_,a,v⟩ := (mem_filter.mp h).2
    nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr u)]
  have g : (B:ℝ)-1 ≤ q F i*F.c i := by
    have t : 0 < q F i := by
      rcases mem_union.mp hi with h|h
      · exact (mem_filter.mp (mem_sdiff.mp h).1).2.1
      exact (mem_filter.mp h).2.1
    have e (j k : ι) : error F B j 0 (Pi.single i 1) k = -F.A k i := by
      simp [error,Pi.single_apply]
    have w := mul_pos t pc
    rw [Distribution.length] at w ⊢
    obtain ⟨j,hj⟩ := nonempty_of_sum_ne_zero w.ne'
    rcases mn j hj 0 (Pi.single i 1) with z|z
    · rw [sum_eq_zero (fun k hk => by
        have v := z k hk
        rw [e,neg_eq_zero] at v
        rw [v]; norm_num)] at w
      exact w.false.elim
    simpa only [e,neg_sq] using z
  have l : F.c i ≤ 12*B := by
    rcases mem_union.mp hi with h|h
    · linarith [(mem_filter.mp (mem_sdiff.mp h).1).2.2]
    exact (mem_filter.mp h).2.2.2.1
  apply le_of_mul_le_mul_right _ pc
  linarith

theorem priceBound (mn : minimum F B) (hb : 4 ≤ B) :
    (∑ j ∈ F.p, income F B j) - price B*(∑ j ∈ F.p, loss F B j) +
      (∑ i, ent F i) ≤ log (cost F B) := by
  have b : (4:ℝ) ≤ B := by exact_mod_cast hb
  have p : 0 < (B:ℝ) := by linarith
  have mass (i : ι) : ∑ j ∈ F.p, F.A j i ^ 2/F.c i = q F i := by
    rw [← sum_div,← Distribution.length,mul_div_cancel_right₀ _ (F.pos i).ne']
  have r : ∑ j ∈ F.p, income F B j = ∑ i ∈ longs F B, q F i*log (F.c i/B) := by
    unfold income
    rw [sum_comm]
    simp_rw [← sum_mul,mass]
  have s : ∑ j ∈ F.p, loss F B j = ∑ i ∈ shorts F B, q F i*(B-F.c i) := by
    unfold loss
    rw [sum_comm]
    simp_rw [mul_div_right_comm _ ((B:ℝ)-F.c _),← sum_mul,mass]
  apply le_trans _ (complementaryPrice F p)
  rw [r,s,shorts,longs,sum_filter,sum_filter,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold ent rate
  have pc := F.pos i
  rcases lt_trichotomy (F.c i) (B:ℝ) with a|a|a
  · rcases (rangeQ F i).1.eq_or_lt with z|z
    · simp [← z]
    have l := (RowTests.norm F B mn i (mem_filter.mpr ⟨mem_univ _,z,a⟩)).2.1
    have u := slope (by linarith : 4 ≤ (B:ℝ)) l a.le
    rw [show (B:ℝ)/F.c i = (F.c i/B)⁻¹ by rw [inv_div],log_inv] at u
    simp only [a.not_gt,ite_false,z,a,and_self,ite_true,price]
    linarith [mul_le_mul_of_nonneg_left u z.le]
  · simp [a,p.ne',sub_eq_add_neg]; linarith
  simp [a,a.not_gt,sub_eq_add_neg]; linarith

theorem maxLoss (mn : minimum F B) (j : ι) :
    loss F B j ≤ ∑ i ∈ shorts F B, F.A j i ^ 2/F.c i := by
  apply sum_le_sum
  intro i hi
  apply div_le_div_of_nonneg_right _ (F.pos i).le
  exact mul_le_of_le_one_right (sq_nonneg _) (by linarith [(RowTests.norm F B mn i hi).2.1])

theorem covered (mn : minimum F B) (S : Finset ι) (sub : S ⊆ F.p)
    (charge : ∑ j ∈ S, multi F B j ≤ (J F B).card) :
    ∑ j ∈ S, loss F B j ≤ (fees F B).card := by
  have dis : Disjoint (shorts F B \ X F B) (J F B) := by
    apply disjoint_left.mpr
    intro i hi h
    exact (mem_filter.mp (mem_sdiff.mp hi).1).2.2.not_ge (mem_filter.mp h).2.2.1
  have t (i : ι) : ∑ j ∈ S, F.A j i ^ 2/F.c i ≤ 1 := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub
      (fun j _ _ => div_nonneg (sq_nonneg _) (F.pos i).le))
    rw [← sum_div,← Distribution.length,mul_div_cancel_right₀ _ (F.pos i).ne']
    exact (rangeQ F i).2
  have g := sum_le_card_nsmul (shorts F B \ X F B) _ 1 (fun i _ => t i)
  rw [nsmul_eq_mul,mul_one] at g
  have v := sum_le_sum (s := S) (fun j _ => maxLoss F B mn j)
  rw [sum_comm,← sum_sdiff (show X F B ⊆ shorts F B from filter_subset _ _)] at v
  unfold multi at charge
  rw [sum_comm] at charge
  rw [fees,card_union_of_disjoint dis,Nat.cast_add]
  exact v.trans (add_le_add g charge)

theorem sufficient (mn : minimum F B) (hb : 16 ≤ B) (S : Finset ι) (sub : S ⊆ F.p)
    (charge : ∑ j ∈ S, multi F B j ≤ (J F B).card)
    (strict : ∀ j ∈ F.p \ S, price B * loss F B j < income F B j)
    (cheap : cost F B ≤ 1) : shorts F B = ∅ := by
  have b : (16:ℝ) ≤ B := by exact_mod_cast hb
  have p : 0 < (B:ℝ) := by linarith
  have g : 0 < price B := (logBudget (by linarith : 4 ≤ (B:ℝ))).1
  have w := priceBound F B mn (by omega)
  have nn (i : ι) (_ : i ∈ univ) : 0 ≤ ent F i := by
    have l := (rangeQ F i).1
    have u := (rangeQ F i).2
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (log_nonpos (by linarith) (by linarith))
  have q := log_nonpos (show 0 ≤ cost F B by unfold cost; positivity) cheap
  have k := mul_le_mul_of_nonneg_left (covered F B mn S sub charge) g.le
  have pay := sum_le_sum (s := F.p \ S) (fun j hj => (strict j hj).le)
  rw [← mul_sum] at pay
  have left : 0 ≤ ∑ j ∈ S, income F B j := by
    apply sum_nonneg
    intro j _
    apply sum_nonneg
    intro i hi
    exact mul_nonneg (div_nonneg (sq_nonneg _) (F.pos i).le)
      (log_nonneg ((one_le_div p).mpr (mem_filter.mp hi).2.le))
  rw [← sum_sdiff sub,← sum_sdiff sub (f := loss F B),mul_add] at w
  have empty : fees F B = ∅ := by
    by_contra h
    have t := sum_lt_sum_of_nonempty (nonempty_iff_ne_empty.mpr h) (gap F B mn hb)
    rw [sum_const,nsmul_eq_mul] at t
    have r := sum_le_sum_of_subset_of_nonneg (subset_univ (fees F B)) (fun i hi _ => nn i hi)
    linarith
  rw [empty,card_empty,Nat.cast_zero,mul_zero] at k
  have s : F.p \ S = ∅ := by
    by_contra h
    have t := sum_lt_sum_of_nonempty (nonempty_iff_ne_empty.mpr h) strict
    rw [← mul_sum] at t
    linarith [sum_nonneg nn]
  have e := sdiff_eq_empty_iff_subset.mp s
  have z := Subset.antisymm sub e
  rw [z] at k
  by_contra ne
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
  have hi' := (mem_filter.mp hi).2
  have a := mul_pos hi'.1 (F.pos i)
  rw [Distribution.length] at a
  obtain ⟨j,hj,t⟩ := exists_ne_zero_of_sum_ne_zero a.ne'
  have nn' (j l : ι) (hl : l ∈ shorts F B) :
      0 ≤ F.A j l ^ 2 * (B-F.c l)/F.c l :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (mem_filter.mp hl).2.2.le)) (F.pos l).le
  have u : 0 < loss F B j := sum_pos' (nn' j) ⟨i,hi,div_pos
    (mul_pos (lt_of_le_of_ne (sq_nonneg _) t.symm) (sub_pos.mpr hi'.2)) (F.pos i)⟩
  exact k.not_gt (mul_pos g (sum_pos' (fun l _ => sum_nonneg (nn' l)) ⟨j,hj,u⟩))
end CodeLattices.Funding
