module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# A basis of solutions on the triangle p ≤ q

Complementing the lower binomial index avoids integer or truncated
subtraction in all boundary cases, even when i is large.
-/

@[expose] public section

namespace Rinds

/-- A binomial coefficient evaluated in the integers. -/
def C (n k : ℕ) : ℤ := (n.choose k : ℤ)

theorem C_pascal (n k : ℕ) : C (n+1) (k+1) = C n k + C n (k+1) := by
  simp only [C, Nat.choose_succ_succ', Int.natCast_add]

@[simp] theorem C_self (n : ℕ) : C n n = 1 := by simp [C]
@[simp] theorem C_zero (n : ℕ) : C n 0 = 1 := by simp [C]
@[simp] theorem C_one (n : ℕ) : C n 1 = n := by simp [C]
@[simp] theorem C_succ_self (n : ℕ) : C (n+1) n = n+1 := by simp [C]
theorem C_vanish {n k : ℕ} (h : n < k) : C n k = 0 := by
  simp [C, Nat.choose_eq_zero_of_lt h]

def T (p q i : ℕ) : ℤ := C (p+q+1) (q+i) - C (p+q+1) (q+i+1)
def V (p q i : ℕ) : ℤ := C (p+q+1) (p+i) - C (p+q+1) (q+i)

theorem T_pascal (p q i : ℕ) :
    T (p+1) (q+1) i = T p (q+1) i + T (p+1) q i := by
  unfold T
  rw [show p+1+(q+1)+1 = p+q+1+1+1 by omega, show p+1+q+1 = p+q+1+1 by omega,
    show p+(q+1)+1 = p+q+1+1 by omega, show q+1+i = q+i+1 by omega]
  rw [C_pascal (p+q+1+1) (q+i), C_pascal (p+q+1+1) (q+i+1)]
  ring

theorem V_pascal (p q i : ℕ) :
    V (p+1) (q+1) i = V p (q+1) i + V (p+1) q i := by
  unfold V
  rw [show p+1+(q+1)+1 = p+q+1+1+1 by omega, show p+1+q+1 = p+q+1+1 by omega,
    show p+(q+1)+1 = p+q+1+1 by omega, show q+1+i = q+i+1 by omega,
    show p+1+i = p+i+1 by omega]
  rw [C_pascal (p+q+1+1) (p+i), C_pascal (p+q+1+1) (q+i)]
  ring

theorem T_diag (p i : ℕ) :
    T (p+1) (p+1) i = T p (p+1) i + V p (p+1) i := by
  unfold T V
  rw [show p+1+(p+1)+1 = p+(p+1)+1+1 by omega, show p+1+i = p+i+1 by omega]
  rw [C_pascal (p+(p+1)+1) (p+i), C_pascal (p+(p+1)+1) (p+i+1)]
  ring

@[simp] theorem V_diag (p i : ℕ) : V p p i = 0 := by simp [V]

@[simp] theorem T_axis_zero (q : ℕ) : T 0 q 0 = q := by simp [T]
@[simp] theorem T_axis_one (q : ℕ) : T 0 q 1 = 1 := by
  simp [T, C_vanish (show q+1 < q+1+1 by omega)]
@[simp] theorem T_axis_high (q i : ℕ) : T 0 q (i+2) = 0 := by
  unfold T
  rw [C_vanish (by omega), C_vanish (by omega), sub_zero]
@[simp] theorem V_axis_zero (q : ℕ) : V 0 q 0 = -(q : ℤ) := by simp [V]
@[simp] theorem V_axis_one (q : ℕ) : V 0 q 1 = q := by simp [V]
@[simp] theorem V_axis_high (q i : ℕ) : V 0 q (i+2) = C (q+1) (i+2) := by
  unfold V
  rw [C_vanish (show 0+q+1 < q+(i+2) by omega)]
  simp

/-- Induction on a triangle using the exact predecessors of the recurrence. -/
theorem triangle_induction {P : ℕ → ℕ → Prop}
    (axis : ∀ q, P 0 q)
    (diag : ∀ p, P p (p+1) → P (p+1) (p+1))
    (step : ∀ p q, p < q → P p (q+1) → P (p+1) q → P (p+1) (q+1)) :
    ∀ p q, p ≤ q → P p q := by
  intro p q hp
  induction h : p + q using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    cases p with
    | zero => exact axis q
    | succ p =>
      cases q with
      | zero => omega
      | succ q =>
        by_cases he : p = q
        · subst q
          exact diag p (ih _ (by omega) _ _ (by omega) rfl)
        · exact step p q (by omega)
            (ih _ (by omega) _ _ (by omega) rfl) (ih _ (by omega) _ _ (by omega) rfl)

end Rinds
