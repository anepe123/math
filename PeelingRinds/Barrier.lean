module

public import PeelingRinds.Sign
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# Two solutions of the absorbing Pascal recurrence

The central strip H has boundary 2^q-1. The difference B has polynomial
boundary. Both vanish on the diagonal. We use them to give an explicit
error bound without taking limits or summing an infinite series.
-/

@[expose] public section

namespace Rinds

def M (r : ℕ) := C (r+r) r

theorem C_nonneg (n k : ℕ) : 0 ≤ C n k := by unfold C; omega

theorem C_pos {n k : ℕ} (h : k ≤ n) : 0 < C n k := by
  unfold C
  exact_mod_cast Nat.choose_pos h

theorem M_pos (r : ℕ) : 0 < M r := C_pos (by omega)

theorem C_double {n k : ℕ} (h : k+k ≤ n) : C (n+1) k ≤ 2*C n k := by
  have hd : 0 < (n+1-k : ℤ) := by omega
  apply le_of_mul_le_mul_right _ hd
  have hm := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_mul_succ_eq n k)
  simp only [Int.natCast_mul, Int.natCast_sub (by omega : k ≤ n+1), Int.natCast_add,
    Int.natCast_one] at hm
  have hv : C n k * (n+1 : ℤ) = C (n+1) k * (n+1-k : ℤ) := hm
  rw [← hv]
  nlinarith [mul_nonneg (C_nonneg n k) (show (0:ℤ) ≤ n+1-2*k by omega)]

theorem C_above_centre (r d : ℕ) : C (r+r+d) r ≤ 2^d * M r := by
  induction d with
  | zero => simp [M]
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ]
    calc
      _ ≤ 2 * C (r+r+d) r := C_double (by omega)
      _ ≤ 2 * (2^d * M r) := mul_le_mul_of_nonneg_left ih (by decide)
      _ = _ := by ring

theorem M_step (r : ℕ) : M (r+1) ≤ 4*M r := by
  have he : C (r+r+1) (r+1) = C (r+r+1) r := by
    rw [show r+r+1 = (r+1)+r by omega]
    unfold C
    rw [Nat.choose_symm_add]
  change C (r+1+(r+1)) (r+1) ≤ _
  rw [show r+1+(r+1) = r+r+1+1 by omega, C_pascal, he]
  have h := C_double (show r+r ≤ r+r from le_rfl)
  unfold M
  omega

def stair (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => stair n k + C n k

theorem stair_succ (n k : ℕ) : stair n (k+1) = stair n k + C n k := rfl

theorem stair_pascal (n k : ℕ) :
    stair (n+1) (k+1) = stair n k + stair n (k+1) := by
  induction k with
  | zero => simp [stair]
  | succ k ih =>
    rw [stair_succ (n+1) (k+1), ih, C_pascal, stair_succ n (k+1), stair_succ n k]
    ring

theorem stair_end (q : ℕ) : stair q q = 2^q - 1 := by
  induction q with
  | zero => simp [stair]
  | succ q ih =>
    rw [stair_pascal, stair_succ q q, C_self, ih, pow_succ]
    ring

def H (p q : ℕ) : ℤ := stair (p+q) q - stair (p+q) p
def B (d p q : ℕ) : ℤ := C (p+q+d) q - C (p+q+d) p

@[simp] theorem H_diag (p : ℕ) : H p p = 0 := by simp [H]
@[simp] theorem B_diag (d p : ℕ) : B d p p = 0 := by simp [B]
@[simp] theorem H_axis (q : ℕ) : H 0 q = 2^q-1 := by
  rw [H, Nat.zero_add, stair_end, stair, sub_zero]

theorem B_axis (d q : ℕ) : B d 0 q = C (q+d) d - 1 := by
  rw [B, Nat.zero_add, C_zero]
  unfold C
  rw [Nat.choose_symm_add]

theorem B_axis_pos {d q : ℕ} (hd : 0 < d) (hq : 0 < q) : 1 ≤ B d 0 q := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [B_axis, Nat.add_succ, C_pascal (q+a) a]
  have := C_pos (show a ≤ q+a by omega)
  have := C_pos (show a+1 ≤ q+a by omega)
  omega

theorem H_step (p q : ℕ) : H (p+1) (q+1) = H p (q+1) + H (p+1) q := by
  unfold H
  rw [show p+1+(q+1) = p+q+1+1 by omega, show p+1+q = p+q+1 by omega,
    show p+(q+1) = p+q+1 by omega, stair_pascal, stair_pascal (p+q+1) p]
  ring

theorem B_step (d p q : ℕ) : B d (p+1) (q+1) = B d p (q+1) + B d (p+1) q := by
  unfold B
  rw [show p+1+(q+1)+d = p+q+d+1+1 by omega, show p+1+q+d = p+q+d+1 by omega,
    show p+(q+1)+d = p+q+d+1 by omega, C_pascal (p+q+d+1) q, C_pascal (p+q+d+1) p]
  ring

theorem H_near (r : ℕ) : H r (r+1) * (r+1 : ℤ) = M r * (2*r+1 : ℤ) := by
  rw [H, stair, add_sub_cancel_left, ← Nat.add_assoc]
  have h := C_next (r+r) r
  have he : C (r+r+1) r = C (r+r+1) (r+1) := by
    rw [Nat.add_assoc]
    unfold C
    rw [Nat.choose_symm_add]
  rw [he,C_pascal]
  push_cast at h
  unfold M
  linear_combination h

theorem B_near (d r : ℕ) :
    B d r (r+1) * (r+1 : ℤ) ≤ (d:ℤ)*2^(1+d)*M r := by
  have hx : B d r (r+1) * (r+1 : ℤ) = (d:ℤ) * C (r+r+(1+d)) r := by
    unfold B
    rw [show r+(r+1)+d = r+r+(1+d) by omega]
    have h := C_next (r+r+(1+d)) r
    push_cast at h
    linear_combination h
  rw [hx, mul_assoc]
  exact mul_le_mul_of_nonneg_left (C_above_centre _ _) (by omega)

/-- A polynomial boundary error propagates with the same Pascal rule. -/
theorem triangle_bound (f : ℕ → ℕ → ℤ) (S A : ℤ) (d : ℕ)
    (hdiag : ∀ p, f p p = 0)
    (hstep : ∀ p q, p < q → f (p+1) (q+1) = f p (q+1) + f (p+1) q)
    (haxis : ∀ q, 0 < q → |f 0 q - S * H 0 q| ≤ A * B d 0 q)
    (p q : ℕ) (h : p ≤ q) : |f p q - S * H p q| ≤ A * B d p q := by
  refine triangle_induction (P := fun p q => |f p q - S * H p q| ≤ A * B d p q)
    ?_ ?_ ?_ p q h
  · intro j
    cases j with
    | zero => simp [hdiag]
    | succ j => exact haxis _ (by omega)
  · intro i _
    simp [hdiag]
  · intro i j hij hl hr
    rw [hstep _ _ hij, H_step, B_step, mul_add, mul_add,
      show f i (j+1) + f (i+1) j - (S * H i (j+1) + S * H (i+1) j) =
        f i (j+1) - S*H i (j+1) + (f (i+1) j - S*H (i+1) j) by ring]
    exact (abs_add_le _ _).trans (add_le_add hl hr)

theorem near_error {f : ℕ → ℕ → ℤ} {d r : ℕ} {S A : ℤ} (hs : 0 ≤ S) (ha : 0 ≤ A)
    (he : |f r (r+1) - S * H r (r+1)| ≤ A * B d r (r+1)) :
    |f r (r+1) - 2*S*M r| * (r+1 : ℤ) ≤ (S+A*d*2^(1+d)) * M r := by
  have hb := mul_le_mul_of_nonneg_left (B_near d r) ha
  have hm := mul_le_mul_of_nonneg_right he (show (0:ℤ) ≤ r+1 by omega)
  have hmul : S * H r (r+1) * (r+1 : ℤ) = S*M r * (2*r+1 : ℤ) := by
    rw [mul_assoc, H_near, mul_assoc]
  have hpos := mul_nonneg hs (M_pos r).le
  have ht := (abs_add_le (f r (r+1) - S * H r (r+1)) (S * H r (r+1) - 2*S*M r))
  rw [sub_add_sub_cancel] at ht
  refine (mul_le_mul_of_nonneg_right ht (show (0:ℤ) ≤ r+1 by omega)).trans ?_
  rw [add_mul]
  have haux : |S * H r (r+1) - 2*S*M r| * (r+1 : ℤ) = S*M r := by
    rw [← abs_of_pos (show (0:ℤ) < r+1 by omega), ← abs_mul,
      show (S * H r (r+1) - 2*S*M r) * (r+1 : ℤ) = -(S*M r) by linarith only [hmul],
      abs_neg, abs_of_nonneg hpos]
  linarith only [hm,hb,haux]

/-- An elementary, quantified substitute for a relative error tending to zero. -/
theorem near_sandwich {t S e : ℤ} {r : ℕ} (hs : 0 < S)
    (he : |t - 2*S*M r| * (r+1 : ℤ) ≤ e * M r) (hr : 1000*e ≤ (r+1 : ℤ)) :
    1999*S*M r ≤ 1000*t ∧ 1000*t ≤ 2001*S*M r := by
  have hm := M_pos r
  have ht : 1000*|t-2*S*M r| ≤ S*M r := by
    apply le_of_mul_le_mul_right _ (show (0:ℤ) < r+1 by omega)
    calc
      _ = 1000*(|t-2*S*M r| * (r+1 : ℤ)) := by ring
      _ ≤ 1000*(e*M r) := mul_le_mul_of_nonneg_left he (by decide)
      _ = 1000*e*M r := by ring
      _ ≤ (r+1 : ℤ)*M r := mul_le_mul_of_nonneg_right hr hm.le
      _ ≤ S*M r * (r+1 : ℤ) := by
        have hq := mul_le_mul_of_nonneg_right (show 1 ≤ S by omega)
          (show 0 ≤ (r+1 : ℤ)*M r by positivity)
        linarith only [hq]
  constructor <;> linarith only [ht, le_abs_self (t-2*S*M r), neg_le_abs (t-2*S*M r)]

end Rinds
