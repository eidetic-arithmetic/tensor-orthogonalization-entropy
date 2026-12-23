module

public import CodeLattices.Minors
public import CodeLattices.Distance

@[expose] public section
/-! Orthogonal frames in integer coordinates with a real helper form.
The determinant of A is measured in the ambient coordinate lattice. -/
noncomputable section
namespace CodeLattices.Distribution
open Matrix Finset Minors
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem disjointMasks (s : Finset ι) : mask s * mask sᶜ = 0 := by
  rw [← sub_eq_of_eq_add' (maskAdd s).symm,Matrix.mul_sub,Matrix.mul_one,maskSq,sub_self]

theorem blockProduct (s : Finset ι) (X Y : Matrix ι ι ℝ) :
    pad s X * pad sᶜ Y = mask s * X * mask s + mask sᶜ * Y * mask sᶜ := by
  unfold pad
  rw [compl_compl,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  have hz : mask s * X * mask s * (mask sᶜ * Y * mask sᶜ) = 0 := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (mask s * X) (mask s) (mask sᶜ),disjointMasks]
    simp
  rw [hz,Matrix.mul_assoc (mask s * X),maskSq,← Matrix.mul_assoc,← Matrix.mul_assoc,
    maskSq,show mask sᶜ * mask s = 0 by simpa using disjointMasks sᶜ]
  simp

theorem mixedGram (s p : Finset ι) (A : Matrix ι ι ℝ) :
    let B := pick s (mask p * A) (mask pᶜ * A)
    Bᵀ * B = pad s (Aᵀ * mask p * A) * pad sᶜ (Aᵀ * mask pᶜ * A) := by
  dsimp only
  rw [blockProduct,splitColumns,transpose_add]
  simp only [transpose_mul, maskT, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  have l (a b : Finset ι) :
      mask a * (mask b * (A * mask s)) = (mask a * mask b) * (A * mask s) :=
    (Matrix.mul_assoc _ _ _).symm
  have r (a b : Finset ι) :
      mask a * (mask b * (A * mask sᶜ)) = (mask a * mask b) * (A * mask sᶜ) :=
    (Matrix.mul_assoc _ _ _).symm
  simp only [l,r, maskSq, disjointMasks,show mask pᶜ * mask p = 0 by
    simpa using disjointMasks pᶜ,Matrix.zero_mul, Matrix.mul_zero, add_zero,zero_add]

def integral (M : Matrix ι ι ℝ) : Prop := ∀ i j, ∃ z : ℤ, M i j = z

theorem integralDet {M : Matrix ι ι ℝ} (h : integral M) : ∃ z : ℤ, M.det = z := by
  choose Z hz using h
  let A := Matrix.of Z
  have e : M = (Int.castRingHom ℝ).mapMatrix A := by ext i j; exact hz i j
  exact ⟨A.det, by rw [e,← RingHom.map_det]; rfl⟩

theorem integralPad {A : Matrix ι ι ℝ} (h : integral A) (s p : Finset ι) :
    integral (pad s (Aᵀ * mask p * A)) := by
  choose Z hz using h
  intro i j
  have g : (Aᵀ * mask p * A) i j = ((∑ k ∈ p, Z k i * Z k j : ℤ) : ℝ) := by
    rw [Matrix.mul_apply,Int.cast_sum]
    simp only [maskR,transpose_apply,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,
      univ_inter,Int.cast_mul,hz]
  refine ⟨(if j ∈ s then (if i ∈ s then ∑ k ∈ p, Z k i * Z k j else 0) else 0) +
    (if i=j then (if i ∈ sᶜ then 1 else 0) else 0),?_⟩
  simp only [pad,Matrix.add_apply,maskR,maskL,g]
  simp only [mask,diagonal_apply,Int.cast_add,apply_ite ((↑) : ℤ → ℝ),Int.cast_zero,Int.cast_one]

structure Frame (ι : Type) [Fintype ι] [DecidableEq ι] where
  p : Finset ι
  A : Matrix ι ι ℝ
  G : Matrix ι ι ℝ
  c : ι → ℝ
  intA : integral A
  pos : ∀ i, 0 < c i
  primary : G * mask p = mask p
  helper : (G - mask p).PosSemidef
  orth : Aᵀ * G * A = diagonal c

variable (F : Frame ι)

def kernel := F.A⁻¹ * (mask F.p * F.A)

theorem nonsingular : F.A.det ≠ 0 := by
  have h := congrArg Matrix.det F.orth
  rw [det_mul,det_mul,det_transpose,det_diagonal] at h
  intro e
  rw [e,zero_mul,zero_mul] at h
  exact (prod_pos (s := univ) fun i _ => F.pos i).ne h

theorem projection : F.A * kernel F = mask F.p * F.A := by
  rw [kernel,← Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (nonsingular F)),
    Matrix.one_mul]

theorem gram : diagonal F.c * kernel F = F.Aᵀ * mask F.p * F.A := by
  rw [← F.orth,Matrix.mul_assoc,projection, Matrix.mul_assoc,← Matrix.mul_assoc F.G,
    F.primary,← Matrix.mul_assoc]

theorem gramPos : (diagonal F.c * kernel F).PosSemidef := by
  rw [gram]
  have h : (mask F.p).PosSemidef :=
    posSemidef_diagonal_iff.mpr (by intro i; split <;> simp)
  simpa using h.conjTranspose_mul_mul_same F.A

theorem otherPos : (diagonal F.c * (1-kernel F)).PosSemidef := by
  rw [Matrix.mul_sub,Matrix.mul_one,gram,← F.orth,← Matrix.sub_mul,← Matrix.mul_sub]
  simpa using F.helper.conjTranspose_mul_mul_same F.A

def weight := prob (kernel F)
def q (i : ι) := kernel F i i

theorem size (s : Finset ι) (hs : weight F s ≠ 0) : s.card = F.p.card :=
  supportSize F.p (nonsingular F) (projection F) s hs

theorem primaryBound (s : Finset ι) (hs : weight F s ≠ 0) :
    0 < weight F s ∧ weight F s ≤ ∏ i ∈ s, q F i :=
  supportedBounds F.p (nonsingular F) (projection F) F.c F.pos (gramPos F) s hs

theorem complementaryBound (s : Finset ι) (hs : weight F s ≠ 0) :
    weight F s ≤ ∏ i ∈ sᶜ, (1-q F i) := by
  have e : F.A * (1-kernel F) = mask F.pᶜ * F.A := by
    rw [Matrix.mul_sub,Matrix.mul_one,projection,sub_eq_iff_eq_add,
      ← Matrix.add_mul,add_comm,maskAdd,Matrix.one_mul]
  have h := (supportedBounds _ (nonsingular F) e F.c F.pos (otherPos F) sᶜ
    (by rw [complementary]; exact hs)).2
  rw [complementary] at h
  simpa [weight,q] using h

theorem minorIdentity (s : Finset ι) (hs : weight F s ≠ 0) :
    F.A.det ^ 2 * weight F s = (∏ i ∈ s, F.c i) *
      (pad sᶜ (F.Aᵀ * mask F.pᶜ * F.A)).det := by
  have e := congrArg Matrix.det (mixedGram s F.p F.A)
  rw [det_mul,det_transpose,← mixed s F.p (projection F),det_mul,det_mul,
    ← gram F,scaled,exactMinor _ (size F) s hs] at e
  apply mul_right_cancel₀ hs
  unfold weight prob at *
  linear_combination e

theorem price (s : Finset ι) (hs : weight F s ≠ 0) :
    ∏ i ∈ s, F.c i ≤ F.A.det ^ 2 * weight F s := by
  have pp := (primaryBound F s hs).1
  have h := mul_pos (sq_pos_of_ne_zero (nonsingular F)) pp
  have pc := prod_pos (s := s) fun i _ => F.pos i
  obtain ⟨z,hz⟩ := integralDet (integralPad F.intA sᶜ F.pᶜ)
  rw [minorIdentity F s hs,hz] at h ⊢
  have p : (0:ℝ) < z := pos_of_mul_pos_right h pc.le
  norm_cast at p
  exact le_mul_of_one_le_right pc.le (by exact_mod_cast (show 1 ≤ z by omega))

theorem rangeQ (i : ι) : 0 ≤ q F i ∧ q F i ≤ 1 := by
  have h  : 0 ≤ (diagonal F.c * kernel F) i i := (gramPos F).diag_nonneg
  have g  : 0 ≤ (diagonal F.c * (1-kernel F)) i i := (otherPos F).diag_nonneg
  simp only [diagonal_mul, Matrix.sub_apply, Matrix.one_apply_eq] at h g
  exact ⟨nonneg_of_mul_nonneg_right h (F.pos i),
    sub_nonneg.mp (nonneg_of_mul_nonneg_right g (F.pos i))⟩

theorem length (i : ι) : q F i * F.c i = ∑ j ∈ F.p, F.A j i ^ 2 := by
  have e := congrArg (fun M : Matrix ι ι ℝ => M i i) (gram F)
  rw [diagonal_mul, Matrix.mul_apply] at e
  rw [q,mul_comm,e]
  simp only [maskR,transpose_apply,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,
    univ_inter,sq]

theorem mass : ∑ i, q F i = F.p.card := by
  have e := Price.average id (weight F) (q F) (fun _ => 1) (marginal (kernel F))
  simp only [id_eq,sum_const,nsmul_eq_mul,mul_one] at e
  rw [← e]
  calc
    _ = ∑ s, weight F s * (F.p.card : ℝ) := by
      apply sum_congr rfl
      intro s _
      by_cases h : weight F s = 0
      · simp [h]
      · rw [size F s h]
    _ = _ := by rw [← sum_mul,weight,total,one_mul]

open Real
def cost (B : ℝ) := F.A.det ^ 2 / B ^ F.p.card

theorem scaledPrice {B : ℝ} (hb : 0 < B) (s : Finset ι) (hs : weight F s ≠ 0) :
    ∏ i ∈ s, F.c i/B ≤ cost F B * weight F s := by
  rw [prod_div_distrib,prod_const,size F s hs,cost,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (price F s hs) (by positivity)

theorem logPrice {B : ℝ} (hb : 0 < B) (s : Finset ι) (hs : weight F s ≠ 0)
    (t : Finset ι) (r : ι → ℝ) (h : weight F s ≤ ∏ i ∈ t, r i) :
    (∑ i ∈ s, log (F.c i/B)) - (∑ i ∈ t, log (r i)) ≤ log (cost F B) := by
  have cp : 0 < cost F B := div_pos (sq_pos_of_ne_zero (nonsingular F)) (pow_pos hb F.p.card)
  have pp := (primaryBound F s hs).1.trans_le h
  have m := log_le_log (prod_pos fun i _ => div_pos (F.pos i) hb)
    ((scaledPrice F hb s hs).trans (mul_le_mul_of_nonneg_left h cp.le))
  rw [log_mul cp.ne' pp.ne',Real.log_prod (fun i _ => (div_pos (F.pos i) hb).ne'),
    Real.log_prod (prod_ne_zero_iff.mp pp.ne')] at m
  exact sub_le_iff_le_add.mpr m

theorem averageBound (f g : Finset ι → ℝ) (d : ℝ)
    (h : ∀ s, weight F s ≠ 0 → f s - g s ≤ d) :
    (∑ s, weight F s * f s) - (∑ s, weight F s * g s) ≤ d := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ s, weight F s * d := by
      apply sum_le_sum
      intro s _
      by_cases a : weight F s = 0
      · simp [a]
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (h s a) (primaryBound F s a).1.le
    _ = d := by rw [← sum_mul,weight,total,one_mul]

theorem localPrice {B : ℝ} (hb : 0 < B) :
    ∑ i, q F i * log ((F.c i/B)/q F i) ≤ log (cost F B) := by
  have e (i : ι) : q F i * log ((F.c i/B)/q F i) =
      q F i * log (F.c i/B) - q F i * log (q F i) := by
    by_cases z : q F i = 0
    · simp [z]
    rw [log_div (div_pos (F.pos i) hb).ne' z,mul_sub]
  simp_rw [e]
  rw [sum_sub_distrib,← Price.average id (weight F) (q F) _ (marginal (kernel F)),
    ← Price.average id (weight F) (q F) (fun i => log (q F i)) (marginal (kernel F))]
  exact averageBound F _ _ _ fun s hs => logPrice F hb s hs s _ (primaryBound F s hs).2

theorem complementaryPrice {B : ℝ} (hb : 0 < B) :
    ∑ i, Distance.rate B (q F i) (F.c i) ≤ log (cost F B) := by
  have other (i : ι) : (∑ s : Finset ι, if i ∈ sᶜ then weight F s else 0) = 1-q F i := by
    unfold weight q
    rw [← total (kernel F),← marginal (kernel F) i,← sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    by_cases h : i ∈ s <;> simp [h]
  simp only [Distance.rate, sum_sub_distrib]
  rw [← Price.average id (weight F) (q F) _ (marginal (kernel F)),
    ← Price.average (fun s => sᶜ) (weight F) (fun i => 1-q F i) _ other]
  exact averageBound F _ _ _ fun s hs => logPrice F hb s hs sᶜ _ (complementaryBound F s hs)

end CodeLattices.Distribution
