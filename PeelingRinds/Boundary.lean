module

public import PeelingRinds.Examples
public import PeelingRinds.Ballot

/-!
# The boundary of the signed recurrence

For the six-letter core, the forward difference of I(p+1,s+q) is
I(p,s+1+q). Consequently the six integrations below are proved by
induction using Pascal's identity. This dispenses with interpolation
and with any appeal to a precomputed polynomial.
-/

@[expose] public section

namespace Rinds

private theorem integrate_axis {p s : ℕ} {f : ℕ → ℤ} (h : p < s)
    (h₀ : I 3 core (p+1) s = f 0)
    (step : ∀ t, f (t+1) = I 3 core p (s+1+t) + f t) (q : ℕ) :
    I 3 core (p+1) (s+q) = f q := by
  induction q with
  | zero => exact h₀
  | succ q ih =>
    rw [← Nat.add_assoc, I_step 3 core (show p ≠ s+q by omega), ih, step]
    rw [show s+q+1 = s+1+q by omega]

private def pol0 (q : ℕ) : ℤ :=
  27390 + 21230 * C (q+1) 1 + 12232 * C (q+1) 2 + 5084 * C (q+1) 3 + 1442 * C (q+1) 4 + 250 * C (q+1) 5 + 20 * C (q+1) 6

private def pol1 (q : ℕ) : ℤ :=
  21230 + 12232 * C (q+1) 1 + 5084 * C (q+1) 2 + 1442 * C (q+1) 3 + 250 * C (q+1) 4 + 20 * C (q+1) 5

private def pol2 (q : ℕ) : ℤ :=
  12232 + 5084 * C (q+1) 1 + 1442 * C (q+1) 2 + 250 * C (q+1) 3 + 20 * C (q+1) 4

private def pol3 (q : ℕ) : ℤ :=
  5084 + 1442 * C (q+1) 1 + 250 * C (q+1) 2 + 20 * C (q+1) 3

private def pol4 (q : ℕ) : ℤ :=
  1442 + 250 * C (q+1) 1 + 20 * C (q+1) 2

private def pol5 (q : ℕ) : ℤ :=
  250 + 20 * C (q+1) 1

private theorem diff6 (q : ℕ) : I 3 core 0 (12+q) = 20 :=
  (I_axis core_below core_open _).trans core_count

private theorem diff5 (q : ℕ) : I 3 core 1 (11+q) = pol5 q := by
  apply integrate_axis (p := 0) (s := 11) (by decide)
  · rw [core_I (by decide)]
    decide +kernel
  · intro t
    rw [diff6]
    unfold pol5
    rw [C_pascal (t+1) 0]
    simp only [C_zero]
    ring

private theorem diff4 (q : ℕ) : I 3 core 2 (10+q) = pol4 q := by
  apply integrate_axis (p := 1) (s := 10) (by decide)
  · rw [core_I (by decide)]
    decide +kernel
  · intro t
    rw [diff5]
    unfold pol4 pol5
    rw [C_pascal (t+1) 0, C_pascal (t+1) 1]
    simp only [C_zero]
    ring

private theorem diff3 (q : ℕ) : I 3 core 3 (9+q) = pol3 q := by
  apply integrate_axis (p := 2) (s := 9) (by decide)
  · rw [core_I (by decide)]
    decide +kernel
  · intro t
    rw [diff4]
    unfold pol3 pol4
    rw [C_pascal (t+1) 0, C_pascal (t+1) 1, C_pascal (t+1) 2]
    simp only [C_zero]
    ring

private theorem diff2 (q : ℕ) : I 3 core 4 (8+q) = pol2 q := by
  apply integrate_axis (p := 3) (s := 8) (by decide)
  · rw [core_I (by decide)]
    decide +kernel
  · intro t
    rw [diff3]
    unfold pol2 pol3
    rw [C_pascal (t+1) 0, C_pascal (t+1) 1, C_pascal (t+1) 2, C_pascal (t+1) 3]
    simp only [C_zero]
    ring

private theorem diff1 (q : ℕ) : I 3 core 5 (7+q) = pol1 q := by
  apply integrate_axis (p := 4) (s := 7) (by decide)
  · rw [core_I (by decide)]
    decide +kernel
  · intro t
    rw [diff2]
    unfold pol1 pol2
    rw [C_pascal (t+1) 0, C_pascal (t+1) 1, C_pascal (t+1) 2, C_pascal (t+1) 3, C_pascal (t+1) 4]
    simp only [C_zero]
    ring

private theorem diff0 (q : ℕ) : I 3 core 6 (6+q) = pol0 q := by
  apply integrate_axis (p := 5) (s := 6) (by decide)
  · rw [core_I (by decide)]
    decide +kernel
  · intro t
    rw [diff1]
    unfold pol0 pol1
    rw [C_pascal (t+1) 0, C_pascal (t+1) 1, C_pascal (t+1) 2, C_pascal (t+1) 3, C_pascal (t+1) 4, C_pascal (t+1) 5]
    simp only [C_zero]
    ring

/-- Linear combination of the seven basis solutions at any point. -/
def blend (f : ℕ → ℤ) : ℤ :=
  -3690 * f 0 + 13850 * f 1 + 12232 * f 2 + 5084 * f 3 +
    1442 * f 4 + 250 * f 5 + 20 * f 6

theorem blend_add (f g h : ℕ → ℤ) (he : ∀ i, f i = g i + h i) :
    blend f = blend g + blend h := by
  unfold blend
  simp only [he]
  ring

def E (p q : ℕ) := A 9 new p q - A 9 old p q
def G (p q : ℕ) := J 9 new p q - J 9 old p q

theorem old_A (p q : ℕ) : A 9 old p q = A 3 core (6+p) (6+q) := by
  change R (frame (3+6) (frame 3 core 6 6) p q) = _
  rw [frame_frame]
  rfl

theorem old_I (p q : ℕ) : I 9 old p q = I 3 core (6+p) (6+q) := by
  change common (frame (3+6) (frame 3 core 6 6) p q)
    (frame (3+6) (frame 3 core 6 6) q p) = _
  rw [frame_frame, frame_frame]
  rfl

theorem E_axis (q : ℕ) : E 0 q = 13850 - 3690 * q := by
  have hk : J 3 core 4 5 = 3690 := by
    rw [J, core_A (by decide), core_I (by decide)]
    decide +kernel
  have hf : I 3 core 5 6 = 21230 := by
    rw [core_I (by decide)]
    decide +kernel
  have h := swap_axis core_below (show 0 < 4 by decide) q
  change A 9 new 0 q - A 3 core 6 (6+q) =
    I 3 core 5 6 - J 3 core 4 5 - J 3 core 5 4 - q * J 3 core 4 5 at h
  rw [core_reflects.jsymm 5 4, hk, hf] at h
  rw [E, old_A]
  change A 9 new 0 q - A 3 core 6 (6+q) = _
  rw [h]
  ring

theorem new_count : R new = 62470 := by
  change R (swapCore 3 core 4) = _
  have := swap_edge (show 0 < 4 by decide) 0
  rw [A, frame_zero] at this
  rw [this]
  decide +kernel

private theorem G_axis (q : ℕ) : G 0 q = E 0 q - 62470 + pol0 q := by
  have hi : I 9 new 0 q = R new :=
    I_axis (core_below.swap 4) (swap_open 3 core 4) q
  unfold G J E
  rw [hi, new_count, old_I, diff0]
  ring

theorem axis_solution (q : ℕ) : E 0 q = blend (T 0 q) ∧ G 0 q = blend (V 0 q) := by
  rw [G_axis, E_axis]
  unfold blend pol0
  simp only [T_axis_zero, T_axis_one, V_axis_zero, V_axis_one,
    T_axis_high q 0, T_axis_high q 1, T_axis_high q 2, T_axis_high q 3, T_axis_high q 4,
    V_axis_high q 0, V_axis_high q 1, V_axis_high q 2, V_axis_high q 3, V_axis_high q 4,
    C_one, Int.natCast_add, Int.natCast_one]
  constructor <;> ring

theorem G_symm (p q : ℕ) : G p q = G q p := by
  have hz : Reflects 9 new := core_reflects.swap core_below 4
  have hw : Reflects 9 old := core_reflects.frame 6
  unfold G
  rw [hz.jsymm p q, hw.jsymm p q]

/-- The closed solution, up to and including the diagonal. -/
theorem solution (p q : ℕ) (hp : p ≤ q) :
    E p q = blend (T p q) ∧ G p q = blend (V p q) := by
  refine triangle_induction
    (P := fun p q => E p q = blend (T p q) ∧ G p q = blend (V p q))
    axis_solution ?_ ?_ p q hp
  · intro p ih
    constructor
    · rw [blend_add _ _ _ (T_diag p), ← ih.1, ← ih.2, G_symm]
      unfold E G
      rw [A_diag, A_diag]
      ring
    · simp [G, blend]
  · intro p q h l r
    constructor
    · rw [blend_add _ _ _ (T_pascal p q), ← l.1, ← r.1]
      unfold E
      rw [A_step _ _ h.ne, A_step _ _ h.ne]
      ring
    · rw [blend_add _ _ _ (V_pascal p q), ← l.2, ← r.2]
      unfold G
      rw [J_step _ _ h.ne, J_step _ _ h.ne]
      ring

theorem gain_formula {n : ℕ} (hn : 17 ≤ n) :
    R (challenger n) - R (reference n) =
      blend (T (half n-9) (half n-9+2*(n-half n))) := by
  have hk : 9 ≤ half n := by unfold half; omega
  have hl : 3 ≤ n-half n := by unfold half; omega
  have h₁ := join_count (legal_shifted hk) (legal_block hl)
  have h₂ := join_count (legal_block (show 3 ≤ half n by omega)) (legal_block hl)
  have h₃ (z : Word) := frame_append 9 z (half n-9) (2*(n-half n))
  have hf (z : Word) : R (frame 9 z (half n-9) (half n-9) ++
      List.range' (half n) (2*(n-half n))) = A 9 z (half n-9) (half n-9+2*(n-half n)) := by
    have he := h₃ z
    rw [show 9+(half n-9) = half n by omega] at he
    exact congrArg R he
  change R (join (half n) (shifted (half n)) (block (n-half n))) -
    R (join (half n) (block (half n)) (block (n-half n))) = _
  rw [h₁, h₂, shifted, old_frame hk, hf new, hf old, ← (solution _ _ (by omega)).1]
  unfold E
  ring

end Rinds
