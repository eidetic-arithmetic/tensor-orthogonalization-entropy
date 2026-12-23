module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! Theorem 10.1, stated directly for integral images.
The only use of L is that every nonzero image of an integer vector
has squared norm at least w and the entries of Z are integers. -/
noncomputable section
namespace CodeLattices.TwoSummands
open Finset Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
variable {T R Z : Matrix n n ℝ} {w : ℝ}

omit [DecidableEq n] in
private theorem ps {M : Matrix n n ℝ} (hm : M.PosSemidef) (x : n → ℝ) :
    0 ≤ x ⬝ᵥ M *ᵥ x := by simpa using hm.dotProduct_mulVec_nonneg x

omit [DecidableEq n] in
private theorem sym {M : Matrix n n ℝ} (hm : M.PosSemidef) (x y : n → ℝ) :
    x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x := by
  have t : Mᵀ = M := by ext i j; simpa using hm.isHermitian.apply i j
  rw [dotProduct_mulVec,← mulVec_transpose,t,dotProduct_comm]

theorem compression (ht : T.PosSemidef) (hr : R.PosSemidef)
    (h : (1-T-R).PosSemidef) (e : Z = T+(w+1) • R) (x : n → ℝ) :
    (Z *ᵥ x) ⬝ᵥ (Z *ᵥ x) ≤ (w+1)*(x ⬝ᵥ Z *ᵥ x) - w*(x ⬝ᵥ T *ᵥ x) := by
  let y := Z *ᵥ x
  have a := ps ht (x-y)
  have b := ps hr ((w+1) • x-y)
  have c := ps h y
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, sym ht x y,sym hr x y] at a b
  simp only [sub_mulVec,one_mulVec,dotProduct_sub] at c
  have d : y ⬝ᵥ y = (y ⬝ᵥ T *ᵥ x) + (w+1)*(y ⬝ᵥ R *ᵥ x) := by
    conv => lhs; rhs; unfold y; rw [e,add_mulVec,smul_mulVec]
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
  change y ⬝ᵥ y ≤ _
  rw [e,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  linarith only [a,b,c,d]

def integral (x : n → ℝ) := ∀ i, ∃ a : ℤ, x i = a

def minimum (Z : Matrix n n ℝ) (w : ℝ) :=
  ∀ x : n → ℝ, integral x → Z *ᵥ x ≠ 0 → w ≤ (Z *ᵥ x) ⬝ᵥ (Z *ᵥ x)

def θ (w : ℝ) := (3+2/w)/4
def α (w : ℝ) := θ w/(2-θ w)

theorem exceptional (hw : 4 ≤ w) (ht : T.PosSemidef) (hr : R.PosSemidef)
    (h : (1-T-R).PosSemidef) (e : Z = T+(w+1) • R) (minZ : minimum Z w)
    (intZ : ∀ i j, ∃ d : ℤ, Z i j = d)
    (i j : n) (ne : i ≠ j) (di : Z i i = 2) (dj : Z j j = 2)
    (ti : θ w < T i i) (tj : θ w < T j j) : Z i j = 0 := by
  have realSym : Z j i = Z i j := by
    rw [e]; simp only [Matrix.add_apply,Matrix.smul_apply]
    have a := ht.isHermitian.apply i j
    have b := hr.isHermitian.apply i j
    simp at a b
    rw [a,b]
  have cap : (1-T).PosSemidef := by simpa using h.add hr
  have test (s : ℤ) (sq : (s:ℝ)^2 = 1) (sgn : s * Z i j ≤ -1) : False := by
    let u : n → ℝ := Pi.single i 1
    let v : n → ℝ := Pi.single j (s:ℝ)
    have iz : integral (u+v) := by
      intro l
      refine ⟨(if l=i then 1 else 0)+(if l=j then s else 0),?_⟩
      simp [u,v,Pi.single_apply]
    have diag (M : Matrix n n ℝ) :
        ((u+v) ⬝ᵥ M *ᵥ (u+v)) + ((u-v) ⬝ᵥ M *ᵥ (u-v)) = 2*(M i i+M j j) := by
      simp only [u,v,mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,dotProduct_add,
        dotProduct_sub,single_dotProduct,mulVec_single,Pi.smul_apply,op_smul_eq_mul,
        col_apply]
      nlinarith [congrArg (fun a : ℝ => M j j * a) sq]
    have low := ps cap (u-v)
    rw [sub_mulVec,one_mulVec,dotProduct_sub] at low
    have uu : (u-v) ⬝ᵥ (u-v) = 2 := by
      simp [u,v,dotProduct_sub,ne,Ne.symm ne]
      nlinarith
    have upper : (u+v) ⬝ᵥ Z *ᵥ (u+v) ≤ 2 := by
      simp only [u,v,mulVec_add,add_dotProduct,dotProduct_add,single_dotProduct,
        mulVec_single,Pi.smul_apply,op_smul_eq_mul,col_apply,realSym,di,dj]
      nlinarith
    have pw : 0 < w := by linarith
    have tt : 1+2/w < (u+v) ⬝ᵥ T *ᵥ (u+v) := by
      unfold θ at ti tj
      linarith [diag T]
    have nz : Z *ᵥ (u+v) ≠ 0 := by
      intro zero
      have hh : (u+v) ⬝ᵥ Z *ᵥ (u+v) = 0 := by rw [zero,dotProduct_zero]
      rw [e,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul] at hh
      nlinarith [ps hr (u+v),show 0 < 2/w by positivity]
    have a := (minZ _ iz nz).trans (compression ht hr h e (u+v))
    have b := mul_lt_mul_of_pos_left tt pw
    rw [mul_add,mul_one,mul_div_cancel₀ _ pw.ne'] at b
    nlinarith [mul_le_mul_of_nonneg_left upper pw.le]
  obtain ⟨d,hd⟩ := intZ i j
  rcases lt_trichotomy d 0 with l|l|l
  · exact (test 1 (by norm_num) (by rw [hd]; norm_cast; omega)).elim
  · rw [hd,l,Int.cast_zero]
  · exact (test (-1) (by norm_num) (by rw [hd]; norm_cast; omega)).elim

theorem exceptionalRank (hw : 4 ≤ w) (ht : T.PosSemidef) (hr : R.PosSemidef)
    (h : (1-T-R).PosSemidef) (e : Z = T+(w+1) • R) (minZ : minimum Z w)
    (intZ : ∀ i j, ∃ d : ℤ, Z i j = d)
    (s : Finset n) (hs : ∀ i ∈ s, Z i i = 2 ∧ θ w < T i i) :
    s.card ≤ R.rank := by
  let f := fun i : ↥s => i.val
  have cap : (1-T).PosSemidef := by simpa using h.add hr
  have eq : (1-T).submatrix f f = (w+1) • R.submatrix f f - 1 := by
    ext i j
    have z : Z (f i) (f j) = if i=j then 2 else 0 := by
      split
      · rename_i iz; subst j; exact (hs i i.property).1
      · rename_i ne
        exact exceptional hw ht hr h e minZ intZ _ _ (fun a => ne (Subtype.ext a))
          (hs _ i.property).1 (hs _ j.property).1 (hs _ i.property).2 (hs _ j.property).2
    rw [e,Matrix.add_apply,Matrix.smul_apply] at z
    simp only [submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply]
    have inj : Function.Injective f := Subtype.val_injective
    simp only [inj.eq_iff,smul_eq_mul] at *
    split <;> split_ifs at z <;> linarith
  have hp : (R.submatrix f f).PosDef := by
    apply posDef_iff_dotProduct_mulVec.mpr
    refine ⟨(hr.submatrix f).isHermitian,?_⟩
    intro x hx
    have v := ps (cap.submatrix f) x
    rw [eq,sub_mulVec,one_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul] at v
    have xx : 0 < x ⬝ᵥ x := lt_of_le_of_ne
      (sum_nonneg fun i _ => mul_self_nonneg (x i)) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
    rw [star_trivial]
    by_contra! he
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ w+1 by linarith) he]
  have b := rank_submatrix_le R f f
  rwa [rank_of_isUnit _ hp.isUnit,Fintype.card_coe] at b

theorem parameters (hw : 4 ≤ w) :
    1/2 ≤ α w ∧ α w ≤ 1 ∧ θ w = α w * (2-θ w) := by
  have pw : 0 < w := by linarith
  have u : 2/w ≤ 1/2 := by rw [div_le_iff₀ pw]; linarith
  have l : 0 < 2/w := by positivity
  have a : 3/4 ≤ θ w := by unfold θ; linarith
  have b : θ w < 1 := by unfold θ; linarith
  have pp : 0 < 2-θ w := by linarith
  unfold α
  rw [le_div_iff₀ pp,div_le_iff₀ pp, div_mul_cancel₀ _ pp.ne']
  exact ⟨by linarith, by linarith, rfl⟩

theorem twoSummands (hw : 4 ≤ w) (ht : T.PosSemidef) (hr : R.PosSemidef)
    (h : (1-T-R).PosSemidef) (e : Z = T+(w+1) • R) (minZ : minimum Z w)
    (intZ : ∀ i j, ∃ d : ℤ, Z i j = d) :
    T.trace ≤ α w * (w+1) * R.trace + (1-α w) * R.rank := by
  classical
  let s := univ.filter (fun i => Z i i = 2 ∧ θ w < T i i)
  have hs (i : n) : i ∈ s ↔ Z i i = 2 ∧ θ w < T i i := by simp [s]
  have r := exceptionalRank hw ht hr h e minZ intZ s fun i hi => (hs i).mp hi
  obtain ⟨lo,hi,eq⟩ := parameters hw
  have cap : (1-T).PosSemidef := by simpa using h.add hr
  have each (i : n) : T i i ≤ α w * (w+1) * R i i +
      (if i ∈ s then 1-α w else 0) := by
    have ub := cap.diag_nonneg (i := i)
    simp only [Matrix.sub_apply,Matrix.one_apply_eq] at ub
    have tb := ht.diag_nonneg (i := i)
    have rb := hr.diag_nonneg (i := i)
    have br := mul_nonneg (show 0 ≤ w+1 by linarith) rb
    have ze : Z i i = T i i + (w+1)*R i i := by
      rw [e,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    have scale : α w * (w+1) * R i i = α w * (Z i i - T i i) := by rw [ze]; ring
    rw [scale]
    split
    · rename_i yes
      rw [(hs i).mp yes |>.1]
      nlinarith
    rename_i no
    rw [add_zero]
    have easy (a : 3*T i i ≤ Z i i) : T i i ≤ α w * (Z i i-T i i) := by
      nlinarith [mul_le_mul_of_nonneg_right lo (show 0 ≤ Z i i - T i i by linarith)]
    obtain ⟨d,hd⟩ := intZ i i
    have dn : 0 ≤ d := by exact_mod_cast (show (0:ℝ) ≤ d by linarith)
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ 3 ≤ d := by omega
    rcases cases with z|z|z|z
    · rw [z,Int.cast_zero] at hd; apply easy; linarith
    · rw [z,Int.cast_one] at hd
      let u : n → ℝ := Pi.single i 1
      have a : u ⬝ᵥ Z *ᵥ u = 1 := by simp [u,hd]
      have b : u ⬝ᵥ T *ᵥ u = T i i := by simp [u]
      have iz : integral u := by
        intro j; refine ⟨if j=i then 1 else 0,?_⟩; simp [u,Pi.single_apply]
      have nz : Z *ᵥ u ≠ 0 := by
        intro zero; rw [zero,dotProduct_zero] at a; norm_num at a
      have l := (minZ u iz nz).trans (compression ht hr h e u)
      rw [a,b] at l
      apply easy
      nlinarith
    · rw [z] at hd; norm_num at hd
      have b : T i i ≤ θ w := le_of_not_gt fun a => no ((hs i).mpr ⟨hd,a⟩)
      rw [hd]
      nlinarith [mul_le_mul_of_nonneg_left b (show 0 ≤ α w by linarith)]
    · have dz : (3:ℝ) ≤ d := by exact_mod_cast z
      apply easy; linarith
  have sum := sum_le_sum (s := univ) fun i _ => each i
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const,nsmul_eq_mul] at sum
  have bound : (s.card:ℝ) ≤ R.rank := by exact_mod_cast r
  simp only [Matrix.trace,diag_apply]
  linarith [mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr hi)]

/-- The lattice form of (6). Integrality of matrix entries is derived
by testing the image hypothesis on the coordinate vectors. -/
theorem latticeBound (L : AddSubgroup (n → ℝ)) (hw : 4 ≤ w)
    (integer : ∀ y ∈ L, integral y)
    (length : ∀ y ∈ L, y ≠ 0 → w ≤ y ⬝ᵥ y)
    (ht : T.PosSemidef) (hr : R.PosSemidef) (h : (1-T-R).PosSemidef)
    (e : Z = T+(w+1) • R) (image : ∀ x, integral x → Z *ᵥ x ∈ L) :
    T.trace ≤ α w * (w+1) * R.trace + (1-α w) * R.rank := by
  apply twoSummands hw ht hr h e (fun x hx => length _ (image x hx))
  intro i j
  have he : integral (Pi.single j 1 : n → ℝ) := by
    intro k
    refine ⟨if k=j then 1 else 0,?_⟩
    simp [Pi.single_apply]
  simpa using integer _ (image _ he) i
end CodeLattices.TwoSummands
