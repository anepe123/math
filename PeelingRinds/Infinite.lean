module

public import PeelingRinds.Boundary
public import PeelingRinds.Sign

/-!
# The uniform family of counterexamples

The two integer bounds below use the six consecutive ratios at m = 9
for odd n and at m = 10 for even n. The negative term is outweighed
by the other six terms in each case.
-/

@[expose] public section

namespace Rinds

private theorem odd_positive {p q : ℕ} (hp : 9 ≤ p+1) (hq : q = 3*(p+1)+13) :
    0 < blend (T p q) := by
  have ht : 0 < T p q 0 := T_positive (by omega) (by omega)
  have h (i : ℕ) (hi : i ≤ 9) := ratio_at hp (by decide : 1 ≤ 13) hi hq
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  norm_num [num,den] at h0 h1 h2 h3 h4 h5
  unfold blend
  linarith only [ht,h0,h1,h2,h3,h4,h5]

private theorem even_positive {p q : ℕ} (hp : 10 ≤ p+1) (hq : q = 3*(p+1)+15) :
    0 < blend (T p q) := by
  have ht : 0 < T p q 0 := T_positive (by omega) (by omega)
  have h (i : ℕ) (hi : i ≤ 10) := ratio_at hp (by decide : 1 ≤ 15) hi hq
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  norm_num [num,den] at h0 h1 h2 h3 h4 h5
  unfold blend
  linarith only [ht,h0,h1,h2,h3,h4,h5]

/-- The same adjacent swap improves every odd n ≥ 33 and every even n ≥ 36. -/
theorem uniform_improvement {n : ℕ} (hn : n = 33 ∨ 35 ≤ n) :
    R (reference n) < R (challenger n) := by
  rw [← sub_pos, gain_formula (by omega)]
  unfold half
  by_cases h : n%2 = 1
  · apply odd_positive <;> omega
  · apply even_positive <;> omega

theorem counterexamples {n : ℕ} (hn : n = 33 ∨ 35 ≤ n) :
    Legal n (reference n) ∧ Legal n (challenger n) ∧ R (reference n) < R (challenger n) :=
  ⟨legal_reference (by omega), legal_challenger (by omega), uniform_improvement hn⟩

theorem not_optimal {n : ℕ} (hn : n = 33 ∨ 35 ≤ n) : ¬ Optimal n (reference n) := by
  intro h
  exact (uniform_improvement hn).not_ge (h.2 _ (legal_challenger (by omega)))

/-- On the original domain these are the only possible cases of optimality. -/
theorem optimal_only_if {n : ℕ} (hn : 8 ≤ n) (h : Optimal n (reference n)) :
    (8 ≤ n ∧ n ≤ 32) ∨ n = 34 := by
  by_contra he
  exact not_optimal (by omega : n = 33 ∨ 35 ≤ n) h

theorem gain31 : R (challenger 31) - R (reference 31) = -21904378032 := by
  rw [gain_formula (by decide)]
  decide +kernel

theorem gain34 : R (challenger 34) - R (reference 34) = -382222378950 := by
  rw [gain_formula (by decide)]
  decide +kernel

end Rinds
