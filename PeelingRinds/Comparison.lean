module

public import PeelingRinds.Layers

/-!
# Carrying a gain through the remaining layers

An arbitrary core need not be invariant under reversal. For this reason
the triangle induction below proves both orientations at the same time.
-/

@[expose] public section

namespace Rinds

/-- Difference after changing only two letters of the core. -/
def gainA (b : ℕ) (z : Word) (r p q : ℕ) : ℤ :=
  A (b+r+2) (swapCore b z r) p q -
    A (b+r+2) (frame b z (r+2) (r+2)) p q

def gainJ (b : ℕ) (z : Word) (r p q : ℕ) : ℤ :=
  J (b+r+2) (swapCore b z r) p q -
    J (b+r+2) (frame b z (r+2) (r+2)) p q

def minor (f k : ℤ) (u : ℕ → ℤ) := -k*u 0 + (f-2*k)*u 1

theorem minor_add (f k : ℤ) (u v w : ℕ → ℤ) (hu : ∀ i, u i = v i + w i) :
    minor f k u = minor f k v + minor f k w := by
  unfold minor
  rw [hu 0,hu 1]
  ring

theorem extend_A (b : ℕ) (z : Word) (r p q : ℕ) :
    A (b+r+2) (frame b z (r+2) (r+2)) p q = A b z (r+2+p) (r+2+q) := by
  unfold A
  rw [Nat.add_assoc b r 2, frame_frame]

theorem extend_I (b : ℕ) (z : Word) (r p q : ℕ) :
    I (b+r+2) (frame b z (r+2) (r+2)) p q = I b z (r+2+p) (r+2+q) := by
  unfold I
  rw [Nat.add_assoc b r 2, frame_frame, frame_frame]

theorem I_above (b : ℕ) (z : Word) (r q : ℕ) :
    F b z r ≤ I b z (r+1) (r+2+q) := by
  induction q with
  | zero => exact le_rfl
  | succ q ih =>
    rw [← Nat.add_assoc, I_step b z (show r ≠ r+2+q by omega)]
    exact ih.trans (le_add_of_nonneg_left (I_nonneg ..))

theorem I_growth (b : ℕ) (z : Word) (r q : ℕ) :
    A b z (r+2) (r+2) + (q:ℤ) * F b z r ≤ I b z (r+2) (r+2+q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← Nat.add_assoc, I_step b z (show r+1 ≠ r+2+q by omega)]
    push_cast
    have hn := I_above b z r (q+1)
    rw [← Nat.add_assoc] at hn
    rw [show r+1+1 = r+2 by omega]
    linarith only [hn,ih]

theorem gainA_axis {b : ℕ} {z : Word} (h : Below b z) {r : ℕ} (hr : 0 < r) (q : ℕ) :
    gainA b z r 0 q = F b z r - J b z r (r+1) - J b z (r+1) r - (q:ℤ)*J b z r (r+1) := by
  rw [gainA, extend_A]
  exact swap_axis h hr q

theorem gainA_vertical {b : ℕ} {z : Word} (h : Below b z) {r : ℕ}
    (hr : 0 < r) (q : ℕ) :
    gainA b z r q 0 = F b z r - J b z r (r+1) - J b z (r+1) r - (q:ℤ)*J b z (r+1) r := by
  have hv := gainA_axis h.reverse hr q
  rw [gainA, swap_A_reverse h, extend_A, A_reverse, F, I_reverse,
    J_reverse, J_reverse] at hv
  rw [gainA, extend_A, F, hv]
  ring

theorem gainJ_eq (b : ℕ) (z : Word) (r p q : ℕ) :
    gainJ b z r p q = gainA b z r p q - I (b+r+2) (swapCore b z r) p q +
      I b z (r+2+p) (r+2+q) := by
  unfold gainJ J gainA
  rw [extend_I]
  ring

def Comparison (b : ℕ) (z : Word) (r : ℕ) (K : ℤ) (p q : ℕ) : Prop :=
  minor (F b z r) K (T p q) ≤ gainA b z r p q ∧
  minor (F b z r) K (T p q) ≤ gainA b z r q p ∧
  minor (F b z r) K (V p q) ≤ gainJ b z r p q ∧
  minor (F b z r) K (V p q) ≤ gainJ b z r q p

theorem compare_axis {b r : ℕ} {K : ℤ} {z : Word} (hz : Below b z)
    (h : Good b z r K) (q : ℕ) : Comparison b z r K 0 q := by
  have hu := mul_le_mul_of_nonneg_left h.plus (show (0:ℤ) ≤ q by omega)
  have hv := mul_le_mul_of_nonneg_left h.minus (show (0:ℤ) ≤ q by omega)
  have ht := swap_total hz h.positive
  change R (swapCore b z r) - A b z (r+2) (r+2) =
    F b z r - J b z r (r+1) - J b z (r+1) r at ht
  have hh := I_axis (hz.swap r) (swap_open ..) q
  have hg := I_growth b z r q
  unfold Comparison
  simp only [minor,T_axis_zero,T_axis_one,V_axis_zero,V_axis_one,gainJ_eq,Nat.add_zero]
  rw [I_symm _ _ q 0, hh, I_symm b z (r+2+q) (r+2),
    gainA_axis hz h.positive, gainA_vertical hz h.positive]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ht,hg,h.plus,h.minus,hu,hv]

theorem compare_diag {b r p : ℕ} {K : ℤ} {z : Word}
    (h : Comparison b z r K p (p+1)) : Comparison b z r K (p+1) (p+1) := by
  obtain ⟨ha,_,_,hj⟩ := h
  have ht : minor (F b z r) K (T (p+1) (p+1)) ≤ gainA b z r (p+1) (p+1) := by
    rw [minor_add _ _ _ _ _ (T_diag p)]
    refine (add_le_add ha hj).trans_eq ?_
    unfold gainA gainJ
    rw [A_diag,A_diag]
    ring
  have hz : minor (F b z r) K (V (p+1) (p+1)) ≤ gainJ b z r (p+1) (p+1) := by
    simp [minor,gainJ]
  exact ⟨ht,ht,hz,hz⟩

theorem gainA_step {p q : ℕ} (b : ℕ) (z : Word) (r : ℕ) (h : p ≠ q) :
    gainA b z r (p+1) (q+1) = gainA b z r p (q+1) + gainA b z r (p+1) q := by
  unfold gainA
  rw [A_step _ _ h, A_step _ _ h]
  ring

theorem gainJ_step {p q : ℕ} (b : ℕ) (z : Word) (r : ℕ) (h : p ≠ q) :
    gainJ b z r (p+1) (q+1) = gainJ b z r p (q+1) + gainJ b z r (p+1) q := by
  unfold gainJ
  rw [J_step _ _ h, J_step _ _ h]
  ring

/-- A common lower solution for the two orientations. -/
theorem compare_frames {b r : ℕ} {K : ℤ} {z : Word} (hz : Below b z)
    (h : Good b z r K) (p q : ℕ) (hp : p ≤ q) : Comparison b z r K p q := by
  refine triangle_induction (P := Comparison b z r K) (compare_axis hz h)
    (fun _ => compare_diag) ?_ p q hp
  intro i j hij hl hr
  obtain ⟨a,c,f,g⟩ := hl
  obtain ⟨a',c',f',g'⟩ := hr
  unfold Comparison
  rw [minor_add _ _ _ _ _ (T_pascal i j), minor_add _ _ _ _ _ (V_pascal i j),
    gainA_step _ _ _ hij.ne, gainA_step _ _ _ hij.ne',
    gainJ_step _ _ _ hij.ne, gainJ_step _ _ _ hij.ne']
  exact ⟨add_le_add a a', (add_le_add c c').trans_eq (add_comm _ _),
    add_le_add f f', (add_le_add g g').trans_eq (add_comm _ _)⟩

theorem T_one_positive {p q : ℕ} (hp : p ≤ q) : 0 < T p q 1 := by
  have hc := C_pos (by omega : q+1 ≤ p+q+1)
  have h : 0 < T p q 1 * (q+(1:ℕ)+1 : ℤ) := by
    rw [T_mul p q 1]
    exact mul_pos hc (by omega)
  exact pos_of_mul_pos_left h (by positivity)

theorem ratio_room {p q : ℕ} (hp : p ≤ q)
    (hq : 100*(q+2) ≤ 301*(p+1)) : 100*T p q 0 < 301*T p q 1 := by
  have ht := T_one_positive hp
  rcases hp.eq_or_lt with he | he
  · subst q
    have hz : T p p 0 = 0 := by
      apply mul_right_cancel₀ (show (p+(0:ℕ)+1 : ℤ) ≠ 0 by omega)
      rw [T_mul p p 0]
      simp
    omega
  · have h₀ := T_positive he (show 0 ≤ p+1 by omega)
    have hh := T_ratio p q 0
    norm_num at hh
    have h₁ : T p q 0 * (p+1 : ℤ) < T p q 1 * (q+2 : ℤ) := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ (q-p : ℤ) by omega)
      have hm := mul_pos h₀ (show 0 < (p+1 : ℤ) by omega)
      linarith only [hh,hm]
    have h₂ := mul_le_mul_of_nonneg_left
      (show 100*(q+2 : ℤ) ≤ 301*(p+1 : ℤ) by omega) ht.le
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (p+1 : ℤ) by omega)
    linarith only [h₁,h₂]

/-- The replacement is profitable throughout a slightly enlarged cone
around the limiting proportion q/p = 3. -/
theorem gain_positive {b r : ℕ} {K : ℤ} {z : Word} (hz : Below b z)
    (h : Good b z r K) {p q : ℕ} (hp : p ≤ q) (hq : 100*(q+2) ≤ 301*(p+1)) :
    0 < gainA b z r p q := by
  apply lt_of_lt_of_le _ (compare_frames hz h p q hp).1
  have ht := T_one_positive hp
  unfold minor
  rcases h.nonneg.eq_or_lt with hK | hK
  · rw [← hK, neg_zero, zero_mul,zero_add,mul_zero,sub_zero]
    exact mul_pos (F_pos ..) ht
  · have hx := mul_lt_mul_of_pos_left (ratio_room hp hq) hK
    have hy := mul_le_mul_of_nonneg_right h.margin ht.le
    linarith only [hx,hy]

end Rinds
