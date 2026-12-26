module

public import PeelingRinds.Classification
public import PeelingRinds.Asymptotic

/-!
# Peeling rinds

The game and the exact conjecture are defined in `PeelingRinds.Basic`
and `PeelingRinds.Words`. For the counterexample see
`Rinds.not_conjecture`, `Rinds.gain33` and `Rinds.counterexamples`.
The exact optimality criterion is `Rinds.classification`. Below,
`Rinds.failure_iff_swap` identifies an explicit local witness. For uniqueness
and exact finite scores see `Rinds.reference_unique` and `Rinds.maximum_scores`.
The fixed-core extension is proved in `Rinds.fixed_core` and
`Rinds.bounded_asymptotic_swap`.
-/

@[expose] public section

namespace Rinds

/-- For every size where the left block has at least nine pairs, the challenger
exchanges exactly one adjacent 8,7 in the reference row. -/
theorem challenger_adjacent {n : ℕ} (hn : 17 ≤ n) :
    Adjacent 7 (reference n) (challenger n) := by
  unfold reference challenger
  rw [old_frame (by unfold half; omega)]
  exact (adjacent_core 3 core 4).framed 9 (half n - 9) (rightBlock n)

/-- Every failure of global optimality is witnessed by the explicit
single swap. This statement also covers sizes below seventeen, where
the proposed challenger cannot be a legal improvement. -/
theorem failure_iff_swap {n : ℕ} (hn : 8 ≤ n) :
    (¬ Optimal n (reference n)) ↔
      Legal n (challenger n) ∧ Adjacent 7 (reference n) (challenger n) ∧
      R (reference n) < R (challenger n) := by
  refine ⟨fun h => ?_, fun h opt => h.2.2.not_ge (opt.2 _ h.1)⟩
  rw [classification hn] at h
  have hc : n = 33 ∨ 35 ≤ n := by omega
  exact ⟨legal_challenger (by omega), challenger_adjacent (by omega), uniform_improvement hc⟩

end Rinds
