module

public import PeelingRinds.Finite
public import PeelingRinds.Infinite

/-!
# Exactly when does the balanced pattern attain the maximum?

A finite exhaustive argument supplies the positive cases. A single
formula handles all failures, including arbitrarily large n.
-/

@[expose] public section

namespace Rinds

theorem reference_unique {n : ℕ} (h : (8 ≤ n ∧ n ≤ 32) ∨ n = 34) :
    UniqueBest n (reference n) := by
  have hh := finite_optima (by omega : 8 ≤ n) (by omega)
  have hc : candidate n = reference n := by
    unfold candidate
    split_ifs <;> first | omega | rfl
  rwa [hc] at hh

/-- The exact classification on the domain of the conjecture. -/
theorem classification {n : ℕ} (hn : 8 ≤ n) :
    Optimal n (reference n) ↔ (8 ≤ n ∧ n ≤ 32) ∨ n = 34 :=
  ⟨optimal_only_if hn, fun h => (reference_unique h).1⟩

theorem first_failure : (∀ n, 8 ≤ n → n < 33 → Optimal n (reference n)) ∧
    ¬ Optimal 33 (reference 33) := by
  exact ⟨fun _ hn ht => (classification hn).mpr (by omega), counterexample33⟩

theorem returns_once : UniqueBest 34 (reference 34) ∧
    ∀ n, 35 ≤ n → ¬ Optimal n (reference n) :=
  ⟨reference_unique (Or.inr rfl),fun _ h => not_optimal (Or.inr h)⟩

/-- Exact optimal values in the finite range, not merely scores of examples. -/
theorem maximum_scores {n : ℕ} (lo : 8 ≤ n) (hi : n ≤ 36) :
    (∃ w, Legal n w ∧ R w = targetScore n) ∧ ∀ v, Legal n v → R v ≤ targetScore n := by
  have h := (finite_optima lo hi).1
  exact ⟨⟨candidate n,h.1,candidate_score lo⟩,
    fun v hv => (h.2 v hv).trans_eq (candidate_score lo)⟩

end Rinds
