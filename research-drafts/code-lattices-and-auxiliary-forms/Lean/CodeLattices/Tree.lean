module

public import CodeLattices.Coordinates

@[expose] public section
noncomputable section
namespace CodeLattices.Tree
open Matrix Finset
open Classical
/-- The constant column is implicit. Its squared norm n is included
in the product of the squared lengths. -/
def Block (n D : ℕ) := ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J),
    Fintype.card I = n ∧ Fintype.card J + 1 = n ∧
    ∃ (x : J → I → ℤ) (w : J → ℤ),
      (∀ j, ∑ i, x j i = 0) ∧
      (∀ j k, ∑ i, x j i*x k i = if j=k then w j else 0) ∧
      (n:ℤ)*(∏ j, w j) = (D:ℤ)^2

theorem leaf : Block 1 1 := by
  refine ⟨Unit,Empty,inferInstance,inferInstance,by simp,by simp,Empty.elim,
    Empty.elim,(fun j => j.elim),(fun j => j.elim),?_⟩
  simp

theorem join {a b D E : ℕ} (s : Block a D) (t : Block b E) (u v : ℤ) (m : ℕ)
    (zero : (a:ℤ)*u+(b:ℤ)*v = 0)
    (cost : ((a:ℤ)+b)*(a*u^2+b*v^2) = (m:ℤ)^2*(a:ℤ)*b) :
    Block (a+b) (m*D*E) := by
  classical
  obtain ⟨I,J,i,j,ia,ja,x,w,hx,gx,dx⟩ := s
  obtain ⟨K,L,k,l,kb,lb,y,z,hy,gy,dy⟩ := t
  let X : Option (J ⊕ L) → I ⊕ K → ℤ
    | none => Sum.elim (fun _ => u) (fun _ => v)
    | some (.inl r) => Sum.elim (x r) (fun _ => 0)
    | some (.inr r) => Sum.elim (fun _ => 0) (y r)
  let W : Option (J ⊕ L) → ℤ
    | none => a*u^2+b*v^2
    | some (.inl r) => w r
    | some (.inr r) => z r
  refine ⟨I ⊕ K,Option (J ⊕ L),inferInstance,inferInstance,by simp [ia,kb],
    by rw [Fintype.card_option,Fintype.card_sum]; omega,X,W,?_,?_,?_⟩
  · rintro (_|(_|_)) <;> simp [Fintype.sum_sum_type,X,hx,hy,ia,kb,zero]
  · rintro (_|(r|r)) (_|(q|q)) <;>
      simp [Fintype.sum_sum_type,X,W,← mul_sum,← sum_mul,hx,hy,gx,gy,ia,kb,sq]
  rw [Fintype.prod_option,Fintype.prod_sum_type]
  simp only [W,Nat.cast_add,Nat.cast_mul]
  calc
    _ = ((a:ℤ)+b)*(a*u^2+b*v^2) * (∏ j, w j) * ∏ r, z r := by ring
    _ = _ := by rw [cost]; linear_combination (m:ℤ)^2 * (b:ℤ) * (∏ r, z r) * dx +
      (m:ℤ)^2 * (D:ℤ)^2 * dy

theorem double {a D : ℕ} (s : Block a D) : Block (a+a) (2*D*D) :=
  join s s 1 (-1) 2 (by ring) (by push_cast; ring)

theorem combine {a b D E : ℕ} (s : Block a D) (t : Block b E) :
    Block (a+b) ((a+b)*D*E) :=
  join s t b (-a) (a+b) (by ring) (by push_cast; ring)

theorem dyadic (k : ℕ) : Block (2^k) (2^(2^k-1)) := by
  induction k with
  | zero => simpa using leaf
  | succ k ih =>
    have hp : 0 < (2:ℕ)^k := by positivity
    have e : 2^(k+1)-1 = 1+(2^k-1)+(2^k-1) := by rw [pow_succ]; omega
    rw [e,pow_succ,mul_two,pow_add,pow_add,pow_one]
    exact double ih

theorem bounded (n : ℕ) (hn : 0 < n) :
    ∃ D, 0 < D ∧ Block n D ∧ D ≤ 2^(n-1)*n^(Nat.log 2 n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let a := 2^Nat.log 2 n
    have ha : a ≤ n := Nat.pow_log_le_self _ hn.ne'
    have pa : 0 < a := by unfold a; positivity
    by_cases e : a = n
    · exact ⟨2^(n-1),by positivity,by rw [← e]; exact dyadic _,
        Nat.le_mul_of_pos_right _ (by positivity)⟩
    let b := n-a
    have pb : 0 < b := by unfold b; omega
    have ab : a+b=n := by unfold b; omega
    have l : b < a := by
      have g := Nat.lt_pow_succ_log_self (by decide : 1<2) n
      rw [pow_succ] at g
      change n < a*2 at g
      omega
    obtain ⟨E,pe,t,u⟩ := ih b (by omega) pb
    have w := combine (dyadic (Nat.log 2 n)) t
    change Block (a+b) ((a+b)*2^(a-1)*E) at w
    rw [ab] at w
    have lg : Nat.log 2 b + 1 ≤ Nat.log 2 n :=
      (Nat.log_lt_iff_lt_pow (by decide : 1<2) pb.ne').mpr l
    refine ⟨_,by exact Nat.mul_pos (Nat.mul_pos hn (by positivity)) pe,w,?_⟩
    have q : b^(Nat.log 2 b) * n ≤ n^(Nat.log 2 n) := by
      calc
        _ ≤ n^(Nat.log 2 b) * n :=
          Nat.mul_le_mul_right n (Nat.pow_le_pow_left (by omega) _)
        _ ≤ _ := by rw [← pow_succ]; exact Nat.pow_le_pow_right hn lg
    calc
      _ ≤ n*2^(a-1)*(2^(b-1)*b^(Nat.log 2 b)) := Nat.mul_le_mul_left _ u
      _ = 2^(a-1+(b-1))*(b^(Nat.log 2 b)*n) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) q
end CodeLattices.Tree
