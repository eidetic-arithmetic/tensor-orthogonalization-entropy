module

public import CodeLattices.Axis

@[expose] public section
noncomputable section
namespace CodeLattices.Stabilization
open Finset
variable {p : ℕ} [Fact p.Prime] {ι Q : Type} [Fintype ι] [AddCommGroup Q] [Fintype Q]

/-- Coordinate description of an orthogonal frame over A* with arbitrary
helper. Q is the ambient quotient by the frame and y records the classes
of projected axes. The pairing law only uses multiples of two axes. -/
structure Data (p : ℕ) (ι Q : Type) [Fintype ι] [AddCommGroup Q] where
  x : ι → Fin p → ℝ
  z : ι → Fin p → ℤ
  c : ι → ℝ
  y : Fin p → Q
  pos : ∀ i, 0 < c i
  norm : ∀ i, ∑ a, x i a ^ 2 ≤ c i
  center : ∀ i a, (p:ℝ)*x i a = p*(z i a:ℝ) - ↑(∑ b, z i b)
  parseval : ∀ a b, ∑ i, x i a*x i b/c i = (if a=b then 1 else 0) - 1/(p:ℝ)
  pair : ∀ a b (k l : ℕ), k • y a = l • y b →
    ∀ i, ∃ n : ℤ, k*x i a-l*x i b = n*c i

variable (F : Data p ι Q)
local notation "D" => Fintype.card Q

omit [Fact p.Prime] in
theorem dual (i : ι) (a : Fin p) : ∃ n : ℤ, (n:ℝ) = (D:ℝ)/F.c i*F.x i a := by
  obtain ⟨n,h⟩ := F.pair a a D 0 (by rw [card_nsmul_eq_zero,zero_smul]) i
  simp only [Nat.cast_zero,zero_mul,sub_zero] at h
  exact ⟨n,by rw [div_mul_eq_mul_div,h,mul_div_cancel_right₀ _ (F.pos i).ne']⟩

omit [Fintype Q] in
theorem integral (i : ι) (h : ((∑ a, F.z i a : ℤ) : ZMod p) = 0)
    (a : Fin p) : ∃ n : ℤ, F.x i a = n := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨F.z i a-k,mul_left_cancel₀ pp.ne' ?_⟩
  rw [F.center,hk,Int.cast_sub,Int.cast_mul,Int.cast_natCast,mul_sub]

theorem outside (low : D < p) : ∃ i, ((∑ a, F.z i a : ℤ) : ZMod p) ≠ 0 := by
  by_contra! h
  let a : Fin p := ⟨0,(Fact.out : p.Prime).pos⟩
  choose u hu using fun i => dual F i a
  choose v hv using fun i => integral F i (h i) a
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e : (↑(∑ i, u i * v i : ℤ) : ℝ) = D*(1-1/(p:ℝ)) := by
    rw [Int.cast_sum,← show ∑ i, F.x i a * F.x i a / F.c i = 1-1/(p:ℝ) by
      simpa using F.parseval a a,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Int.cast_mul,hu,← hv]
    ring
  have t : (p:ℤ) ∣ (D:ℤ) := by
    refine ⟨D - ∑ i, u i*v i,?_⟩
    suffices (D:ℝ) = p*((D:ℝ)-↑(∑ i, u i*v i : ℤ)) by exact_mod_cast this
    rw [e]; field_simp; ring
  exact (not_le.mpr low) (Nat.le_of_dvd Fintype.card_pos (Int.natCast_dvd_natCast.mp t))

theorem narrow (low : D < p) (i : ι) (nz : ((∑ a, F.z i a : ℤ) : ZMod p) ≠ 0) :
    D = p-1 ∧ (p:ℝ)*F.c i = D ∧
    ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ ∀ a, p*F.x i a = r ∨ p*F.x i a = -r*D := by
  choose u hu using dual F i
  have e := Axis.exceptional _ u _ D _ Fintype.card_pos low (F.pos i) (F.norm i)
    nz (F.center i) hu
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have aux (d : D = p-1) (ce : F.c i = ∑ a, F.x i a ^ 2)
      (r : ℝ) (r2 : r^2 = 1)
      (v : ∀ a, p*F.x i a = r ∨ p*F.x i a = -r*((p:ℝ)-1)) :
      (p:ℝ)*F.c i = D ∧ ∀ a, p*F.x i a = r ∨ p*F.x i a = -r*D := by
    have dd : (D:ℝ) = p-1 := by rw [d,Nat.cast_sub (Fact.out : p.Prime).one_le]; norm_num
    rw [dd]
    refine ⟨?_,v⟩
    have z : ∑ a, (p:ℝ)*F.x i a = 0 := by
      simp_rw [F.center]
      rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Int.cast_sum,sub_self]
    have w (a : Fin p) : p^2*F.x i a ^ 2 = (r-r*(p-1))*(p*F.x i a)+(p-1) := by
      rw [← mul_pow]
      rcases v a with g|g
      · rw [g]; linear_combination ((p:ℝ)-1)*r2
      · rw [g]; linear_combination ((p:ℝ)-1)*r2
    apply mul_left_cancel₀ pp.ne'
    rw [ce,← mul_assoc,← sq,mul_sum]
    simp_rw [w]
    rw [sum_add_distrib,← mul_sum,z,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rcases e with ⟨d,c,v⟩|⟨d,c,v⟩
  · have t := aux d c (-1) (by norm_num) (by simpa using v)
    exact ⟨d,t.1,-1,Or.inr rfl,t.2⟩
  · have t := aux d c 1 (by norm_num) (by simpa [neg_sub] using v)
    exact ⟨d,t.1,1,Or.inl rfl,t.2⟩

theorem collision (hp : 5 ≤ p) (low : D < p) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ F.y a = F.y b ∧ F.y a = F.y c := by
  obtain ⟨i,nz⟩ := outside F low
  obtain ⟨d,pc,r,hr,v⟩ := narrow F low i nz
  let S := univ.filter fun a => p*F.x i a = r
  have z : ∑ a, (p:ℝ)*F.x i a = 0 := by
    simp_rw [F.center]
    rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Int.cast_sum,sub_self]
  have f (a : Fin p) : p*F.x i a = (if a ∈ S then r+r*D else 0) - r*D := by
    by_cases h : p*F.x i a = r
    · simp [S,h]
    · rw [ite_eq_right (by simp [S,h]),(v a).resolve_left h]; ring
  simp_rw [f] at z
  rw [sum_sub_distrib,sum_ite_mem,univ_inter,sum_const,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at z
  have dd : (D:ℝ)+1 = p := by exact_mod_cast (show D+1=p by omega)
  have sc : S.card = D := by
    suffices (S.card:ℝ) = D by exact_mod_cast this
    apply mul_right_cancel₀ (show (p:ℝ) ≠ 0 by positivity)
    rcases hr with h|h <;> rw [h] at z <;> rw [← dd] at z ⊢ <;> linarith
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp (show 2 < S.card by omega)
  have g (j : Fin p) (hj : j ∈ S) (k l : Fin D) (h : k.val • F.y a = l.val • F.y j) :
      k = l := by
    obtain ⟨n,hn⟩ := F.pair a j _ _ h i
    have t : ((k.val:ℝ)-l.val)*r = n*D := by
      rw [← pc]
      calc
        _ = (p:ℝ)*(k.val*F.x i a-l.val*F.x i j) := by
          linear_combination -(k.val:ℝ)*(mem_filter.mp ha).2 + (l.val:ℝ)*(mem_filter.mp hj).2
        _ = _ := by rw [hn]; ring
    have dvd : (D:ℤ) ∣ (k.val:ℤ)-l.val := by
      rcases hr with e|e <;> rw [e] at t
      · refine ⟨n,?_⟩
        rw [mul_one,mul_comm (n:ℝ)] at t
        exact_mod_cast t
      · refine ⟨-n,?_⟩
        have w : (k.val:ℝ)-l.val = D*(-(n:ℝ)) := by linarith
        exact_mod_cast w
    have q := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by omega)
    exact Fin.ext (by omega)
  let u : Fin D → Q := fun k => k.val • F.y a
  have sur := ((Fintype.bijective_iff_injective_and_card u).mpr
    ⟨fun k l => g a ha k l,Fintype.card_fin _⟩).2
  have same (j : Fin p) (hj : j ∈ S) : F.y a = F.y j := by
    obtain ⟨k,hk⟩ := sur (F.y j)
    let l : Fin D := ⟨1,by omega⟩
    have w := g j hj k l (by simpa [l,u] using hk)
    rw [w] at hk
    simpa [l,u] using hk
  exact ⟨a,b,c,ab,ac,bc,same b hb,same c hc⟩

theorem large (hp : 5 ≤ p) (low : D < p) (i : ι) (a b : Fin p)
    (h : F.y a = F.y b) (ne : F.x i a ≠ F.x i b) : 2 ≤ F.c i := by
  have pp : (0:ℝ) < p := by positivity
  by_cases nz : ((∑ j, F.z i j : ℤ) : ZMod p) = 0
  · choose u hu using integral F i nz
    have zero : ∑ j, F.x i j = 0 := by
      apply mul_left_cancel₀ pp.ne'
      rw [mul_zero,mul_sum]
      simp_rw [F.center]
      rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Int.cast_sum,sub_self]
    have neg : ∃ j, F.x i j < 0 := by
      by_contra! nn
      have t := (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp zero
      exact ne ((t a (mem_univ _)).trans (t b (mem_univ _)).symm)
    have pos : ∃ j, 0 < F.x i j := by
      by_contra! nn
      have t := (sum_eq_zero_iff_of_nonpos (fun j _ => nn j)).mp zero
      exact ne ((t a (mem_univ _)).trans (t b (mem_univ _)).symm)
    obtain ⟨k,hk⟩ := neg
    obtain ⟨l,hl⟩ := pos
    have e := Axis.endpoints _ _ _ (hk.trans hl)
    have xk : F.x i k ≤ -1 := by
      rw [hu] at hk ⊢
      have t : u k < 0 := by exact_mod_cast hk
      exact_mod_cast (show u k ≤ -1 by omega)
    have xl : 1 ≤ F.x i l := by
      rw [hu] at hl ⊢
      have t : 0 < u l := by exact_mod_cast hl
      exact_mod_cast (show 1 ≤ u l by omega)
    nlinarith [F.norm i]
  obtain ⟨d,pc,r,hr,v⟩ := narrow F low i nz
  obtain ⟨n,hn⟩ := F.pair a b 1 1 (by simpa using h) i
  simp only [Nat.cast_one,one_mul] at hn
  have w : (p:ℝ)*F.x i a-p*F.x i b = n*D := by rw [← mul_sub,hn,← pc]; ring
  have dd : (D:ℝ)+1 = p := by exact_mod_cast (show D+1=p by omega)
  have m : (n:ℝ)*D = p ∨ (n:ℝ)*D = -(p:ℝ) := by
    rcases v a with x|x <;> rcases v b with y|y
    · exact (ne (mul_left_cancel₀ pp.ne' (x.trans y.symm))).elim
    · rcases hr with e|e <;> rw [x,y,e] at w <;> first | left; linarith | right; linarith
    · rcases hr with e|e <;> rw [x,y,e] at w <;> first | left; linarith | right; linarith
    exact (ne (mul_left_cancel₀ pp.ne' (x.trans y.symm))).elim
  have dvd : (D:ℤ) ∣ (p:ℤ) := by
    rcases m with m|m
    · refine ⟨n,?_⟩
      rw [mul_comm] at m
      exact_mod_cast m.symm
    · refine ⟨-n,?_⟩
      have w : (p:ℝ) = D*(-(n:ℝ)) := by linarith
      exact_mod_cast w
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp (Int.natCast_dvd_natCast.mp dvd) with g|g <;> omega

omit [Fact p.Prime] [Fintype Q] in
theorem roots (a b c : Fin p) (ab : a ≠ b) (ac : a ≠ c) :
    ∑ i, (F.x i a-F.x i b)*(F.x i a-F.x i c)/F.c i =
      1 + (if b=c then 1 else 0) := by
  simp only [sub_mul,mul_sub,sub_div,sum_sub_distrib,F.parseval,ite_true,
    ite_eq_right ac,ite_eq_right ab.symm]
  ring

/-- Arbitrary-helper lower bound in projected-axis coordinates. -/
theorem optimal (hp : 5 ≤ p) (F : Data p ι Q) : p ≤ D := by
  classical
  by_contra! low
  obtain ⟨a,b,c,ab,ac,bc,hb,hc⟩ := collision F hp low
  choose n hn using F.pair a b 1 1 (by simpa using hb)
  choose m hm using F.pair a c 1 1 (by simpa using hc)
  simp only [Nat.cast_one,one_mul] at hn hm
  have expand (i : ι) (u v : ℤ) :
      ((u:ℝ)*F.c i)*((v:ℝ)*F.c i)/F.c i = u*v*F.c i := by
    have := F.pos i
    field_simp
  have e := roots F a b b ab ab
  have f := roots F a b c ab ac
  simp only [hn,hm,expand,ite_true,ite_eq_right bc,add_zero,one_add_one_eq_two] at e f
  have nz : ∃ i, n i ≠ 0 := by
    by_contra! h
    simp [h] at e
  obtain ⟨i,hi⟩ := nz
  have big := large F hp low i a b hb (sub_ne_zero.mp
    ((hn i).trans_ne (mul_ne_zero (by exact_mod_cast hi) (F.pos i).ne')))
  have nn (j : ι) (_ : j ∈ univ.erase i) : 0 ≤ (n j:ℝ)*n j*F.c j :=
    mul_nonneg (mul_self_nonneg _) (F.pos j).le
  have l : 1 ≤ (n i:ℝ)*n i := by
    have t : 0 < n i*n i := mul_self_pos.mpr hi
    exact_mod_cast (show 1 ≤ n i*n i by omega)
  rw [← sum_erase_add _ _ (mem_univ i)] at e
  have zero : ∑ j ∈ univ.erase i, (n j:ℝ)*n j*F.c j = 0 := by
    nlinarith [sum_nonneg nn]
  rw [sum_eq_single i] at f
  · have r : n i*m i ≤ 0 ∨ 1 ≤ n i*m i := by omega
    rcases r with h|h
    · have t : (n i:ℝ)*m i ≤ 0 := by exact_mod_cast h
      linarith [mul_nonpos_of_nonpos_of_nonneg t (F.pos i).le]
    · have t : 1 ≤ (n i:ℝ)*m i := by exact_mod_cast h
      nlinarith
  · intro j hj ne
    have z := (sum_eq_zero_iff_of_nonneg nn).mp zero j (mem_erase.mpr ⟨ne,hj⟩)
    have t := (mul_eq_zero.mp z).resolve_right (F.pos j).ne'
    rw [mul_self_eq_zero.mp t,zero_mul,zero_mul]
  · simp
end CodeLattices.Stabilization
