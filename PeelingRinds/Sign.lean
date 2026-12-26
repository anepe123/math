module

public import PeelingRinds.Ballot
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-!
# Signs of the ballot numbers

Cross multiplication over the integers avoids division, real analysis
and differentiation. The ratio at the smallest admissible m gives a lower
bound for the entire parity class.
-/

@[expose] public section

namespace Rinds

theorem C_next (n k : ℕ) :
    C n (k+1) * (k+1 : ℤ) = C n k * (n-k : ℤ) := by
  by_cases hn : k ≤ n
  · have h := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_succ_right_eq n k)
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.natCast_sub hn] at h
    exact h
  · rw [C_vanish (show n < k+1 by omega), C_vanish (show n < k by omega)]
    simp

theorem T_mul (p q i : ℕ) :
    T p q i * (q+i+1 : ℤ) = C (p+q+1) (q+i) * (q+2*i-p : ℤ) := by
  have h := C_next (p+q+1) (q+i)
  push_cast at h
  unfold T
  linear_combination -h

theorem T_positive {p q i : ℕ} (h : p < q) (hi : i ≤ p+1) : 0 < T p q i := by
  have hc : 0 < C (p+q+1) (q+i) := by
    unfold C
    exact_mod_cast Nat.choose_pos (show q+i ≤ p+q+1 by omega)
  have hv : 0 < T p q i * (q+i+1 : ℤ) := by
    rw [T_mul]
    exact mul_pos hc (by omega)
  exact pos_of_mul_pos_left hv (by positivity)

/-- Consecutive ballot numbers without denominators. -/
theorem T_ratio (p q i : ℕ) :
    T p q (i+1) * ((q+i+2) * (q+2*i-p) : ℤ) =
      T p q i * ((p+1-i) * (q+2*i-p+2) : ℤ) := by
  have hn := C_next (p+q+1) (q+i)
  have ht := T_mul p q i
  have hs := T_mul p q (i+1)
  push_cast at hn hs
  rw [← Nat.add_assoc q i 1] at hs
  apply mul_right_cancel₀ (show (q+i+1 : ℤ) ≠ 0 by omega)
  linear_combination
    ((q+i+1 : ℤ)*(q+2*i-p : ℤ)) * hs + ((q+2*i-p : ℤ)*(q+2*i-p+2 : ℤ)) * hn -
      ((p+1-i : ℤ)*(q+2*i-p+2 : ℤ)) * ht

def num (u v : ℤ) : ℤ := u * (2*u+v+3)
def den (u v : ℤ) : ℤ := (3*u+v+2) * (2*u+v+1)

theorem ratio_mono {u t v : ℤ} (hu : 0 ≤ u) (ht : 0 ≤ t) (hv : 1 ≤ v) :
    num u v * den (u+t) v ≤ num (u+t) v * den u v := by
  have he : num (u+t) v * den u v - num u v * den (u+t) v =
      t * (4*(v-1)*u*(u+t) + (v+1)*(v+2)*(2*(2*u+t)+v+3)) := by
    unfold num den
    ring
  rw [← sub_nonneg, he]
  have : 0 ≤ v-1 := by omega
  positivity

/-- Bound the ratio by its value at m = a. Here m = p+1 and q = 3m+b. -/
theorem ratio_at {p q a b i : ℕ} (hp : a ≤ p+1) (hb : 1 ≤ b) (hi : i ≤ a)
    (hq : q = 3*(p+1)+b) :
    num (a-i) (b+4*i) * T p q i ≤ den (a-i) (b+4*i) * T p q (i+1) := by
  let u : ℤ := a-i
  let t : ℤ := p+1-a
  let v : ℤ := b+4*i
  have hu : 0 ≤ u := by unfold u; omega
  have ht : 0 ≤ t := by unfold t; omega
  have hv : 1 ≤ v := by unfold v; omega
  have ht0 : 0 < T p q i := T_positive (by omega) (by omega)
  have hmon := mul_le_mul_of_nonneg_right (ratio_mono hu ht hv) ht0.le
  have hd : 0 < den (u+t) v := by unfold den; positivity
  have hr : T p q (i+1) * den (u+t) v = T p q i * num (u+t) v := by
    have h := T_ratio p q i
    have h' : (q : ℤ) = 3*(p+1)+b := by omega
    unfold den num u v t
    rw [h'] at h
    linear_combination h
  change num u v * T p q i ≤ den u v * T p q (i+1)
  apply le_of_mul_le_mul_right _ hd
  calc
    _ = num u v * den (u+t) v * T p q i := by ring
    _ ≤ num (u+t) v * den u v * T p q i := hmon
    _ = den u v * (T p q i * num (u+t) v) := by ring
    _ = _ := by rw [← hr]; ring

end Rinds
