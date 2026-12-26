module

public import PeelingRinds.Grid

/-!
# A local transposition

With r layers in place let a and c be the next two fresh labels. Replace
c a S a c by a c S a c. Computations for one end are reused at the other
end by reversal. No symmetry assumption on the innermost word is needed.
-/

@[expose] public section

namespace Rinds

/-- A transposition of labels, also useful for mapping back from a fresh alphabet. -/
def exchange (a c i : ℕ) : ℕ := if i = a then c else if i = c then a else i

theorem exchange_injective (a c : ℕ) : Function.Injective (exchange a c) := by
  intro x y h
  unfold exchange at h
  split_ifs at h <;> omega

@[simp] theorem exchange_left (a c : ℕ) : exchange a c a = c := by simp [exchange]
@[simp] theorem exchange_right (a c : ℕ) : exchange a c c = a := by
  unfold exchange
  split_ifs <;> omega

theorem Below.fixed {a : ℕ} {s : Word} (hs : Below a s) :
    s.map (exchange a (a+1)) = s := by
  have h : ∀ x ∈ s, exchange a (a+1) x = x := by
    intro x hx
    have := hs _ hx
    unfold exchange
    split_ifs <;> omega
  exact (List.map_congr_left (g := id) h).trans (List.map_id _)

theorem Below.frame {b : ℕ} {z : Word} (h : Below b z) (r : ℕ) :
    Below (b+r) (Rinds.frame b z r r) := by
  intro x hx
  simp only [Rinds.frame, List.mem_append, List.mem_reverse, List.mem_range'_1] at hx
  rcases hx with (hx | hx) | hx
  · exact hx.2
  · have := h _ hx
    omega
  · exact hx.2

theorem Below.reverse {b : ℕ} {z : Word} (h : Below b z) : Below b z.reverse :=
  fun x hx => h x (List.mem_reverse.mp hx)

def swapCore (b : ℕ) (z : Word) (r : ℕ) : Word :=
  let a := b+r
  a :: (a+1) :: (frame b z r r ++ [a,a+1])

theorem swap_open (b : ℕ) (z : Word) (r : ℕ) : OpenCore (swapCore b z r) := by
  refine ⟨b+r,b+r+1,(b+r+1) :: (frame b z r r ++ [b+r]),?_, by omega⟩
  simp [swapCore]

theorem Below.swap {b : ℕ} {z : Word} (h : Below b z) (r : ℕ) :
    Below (b+r+2) (swapCore b z r) := by
  intro x hx
  simp only [swapCore, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx | hx | hx | hx
  · omega
  · omega
  · have := h.frame r _ hx
    omega
  · omega
  · omega

theorem swap_reverse {b : ℕ} {z : Word} (h : Below b z) (r : ℕ) :
    (swapCore b z r).reverse.map (exchange (b+r) (b+r+1)) = swapCore b z.reverse r := by
  simp only [swapCore, List.reverse_cons, List.reverse_append, List.reverse_nil,
    List.nil_append, List.singleton_append, List.map_cons, List.map_append,
    List.map_nil, exchange_left, exchange_right, frame_reverse, (h.reverse.frame r).fixed]
  simp

theorem A_reverse (b : ℕ) (z : Word) (p q : ℕ) : A b z.reverse p q = A b z q p := by
  unfold A
  rw [← frame_reverse, R_reverse]

theorem I_reverse (b : ℕ) (z : Word) (p q : ℕ) : I b z.reverse p q = I b z p q := by
  unfold I common
  rw [← frame_reverse, ← frame_reverse, reads_reverse, reads_reverse, Finset.inter_comm]

theorem J_reverse (b : ℕ) (z : Word) (p q : ℕ) : J b z.reverse p q = J b z q p := by
  unfold J
  rw [A_reverse, I_reverse, I_symm]

theorem swap_A_reverse {b : ℕ} {z : Word} (h : Below b z) (r p q : ℕ) :
    A (b+r+2) (swapCore b z.reverse r) p q = A (b+r+2) (swapCore b z r) q p := by
  rw [← swap_reverse h, R_frame_map _ _ _ (exchange_injective _ _), A_reverse]
  intro i hi
  unfold exchange
  split_ifs <;> omega

/-- One step inside the modified core. The common continuation begins
by removing the second copy of the exterior letter. -/
theorem swap_tail_aux {a : ℕ} {s : Word} (hs : Below a s) (hn : s ≠ []) :
    R ((a+1) :: (s ++ [a,a+1])) = R (s ++ [a,a+1]) + R (a :: s) := by
  have hx : R ((a+1) :: s) = R (a :: s) := by
    simpa only [List.map_cons, exchange_left, hs.fixed] using
      R_map _ (exchange_injective a (a+1)) (a :: s)
  have ho : common ((s ++ [a]) ++ [a+1]) ((a+1) :: (s ++ [a])) = R (s ++ [a]) := by
    cases s with
    | nil => contradiction
    | cons x t =>
      have h := hs x (by simp)
      simpa only [List.cons_append] using
        common_wrap (a := x) (b := a+1) (c := a) (by omega) (by omega) (by omega) t
  rw [show s ++ [a,a+1] = (s ++ [a]) ++ [a+1] by simp, R_same, ho,
    R_ne (show a+1 ≠ a by omega), hx]
  ring

theorem swap_tail {b : ℕ} {z : Word} (h : Below b z) {r : ℕ} (hr : 0 < r) :
    R (swapCore b z r).tail - R (frame b z (r+2) (r+2)).tail = -J b z r (r+1) := by
  have hn : frame b z r r ≠ [] := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [frame_left]
    simp
  rw [frame_left b z (r+1), List.tail_cons]
  change R ((b+r+1) :: (frame b z r r ++ [b+r,b+r+1])) -
      A b z (r+1) (r+2) = _
  have h₁ : R (frame b z r r ++ [b+r,b+r+1]) = A b z r (r+2) := by
    unfold A
    rw [frame_right, frame_right, ← Nat.add_assoc]
    simp
  have h₂ : R ((b+r) :: frame b z r r) = A b z (r+1) r := by rw [A, frame_left]
  rw [swap_tail_aux (h.frame r) hn, h₁, h₂, A_step b z (show r ≠ r+1 by omega), A_diag]
  unfold J
  rw [I_symm b z (r+1) r]
  ring

theorem swap_sum (b : ℕ) (z : Word) (r : ℕ) :
    R (swapCore b z r) = R (swapCore b z r).tail +
      R (swapCore b z r).reverse.tail := by
  have aux (x y : ℕ) (u : Word) (h : x ≠ y) :
      R (x :: (u ++ [y])) =
        R (x :: (u ++ [y])).tail + R (x :: (u ++ [y])).reverse.tail := by
    rw [R_ne h]
    have he : (x :: (u ++ [y])).reverse.tail = (x :: u).reverse := by
      simp
    rw [he, R_reverse, List.tail_cons]
  simpa [swapCore] using aux (b+r) (b+r+1) ((b+r+1) :: (frame b z r r ++ [b+r])) (by omega)

theorem swap_total {b : ℕ} {z : Word} (h : Below b z) {r : ℕ} (hr : 0 < r) :
    R (swapCore b z r) - A b z (r+2) (r+2) =
      I b z (r+1) (r+2) - J b z r (r+1) - J b z (r+1) r := by
  have h₁ := swap_tail h hr
  have h₂ := swap_tail h.reverse hr
  have he : R (swapCore b z.reverse r).tail = R (swapCore b z r).reverse.tail := by
    have tail (w : Word) (f : ℕ → ℕ) : (w.map f).tail = w.tail.map f := by cases w <;> rfl
    rw [← swap_reverse h, tail, R_map _ (exchange_injective _ _)]
  rw [frame_left, List.tail_cons] at h₁
  rw [he, frame_left, List.tail_cons, J_reverse] at h₂
  change _ - A b z (r+1) (r+2) = _ at h₁
  change _ - A b z.reverse (r+1) (r+2) = _ at h₂
  rw [A_reverse] at h₂
  rw [swap_sum, A_diag]
  unfold J at *
  rw [I_symm b z (r+2) (r+1)]
  linarith only [h₁,h₂]

/-- With a fresh suffix, changing only the first symbol preserves the
difference of the counts. -/
theorem first_difference {a c b : ℕ} (ha : a < b) (hc : c < b) (w : Word) (q : ℕ) :
    R ((a :: w) ++ List.range' b q) - R ((c :: w) ++ List.range' b q) =
    R (a :: w) - R (c :: w) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [extend_step ha, extend_step hc]
    omega

/-- The entire horizontal boundary follows from two differences at q = 0. -/
theorem swap_axis {b : ℕ} {z : Word} (h : Below b z) {r : ℕ} (hr : 0 < r) (q : ℕ) :
    A (b+r+2) (swapCore b z r) 0 q - A b z (r+2) (r+2+q) =
    I b z (r+1) (r+2) - J b z r (r+1) - J b z (r+1) r - q * J b z r (r+1) := by
  have ho : frame b z (r+2) (r+2) =
      (b+r+1) :: (b+r) :: (frame b z r r ++ [b+r,b+r+1]) := by
    simp only [frame_left, frame_right]
    simp [Nat.add_assoc]
  have hq (q : ℕ) : A b z (r+2) (r+2+q) =
      R (frame b z (r+2) (r+2) ++ List.range' (b+r+2) q) := by
    rw [show b+r+2 = b+(r+2) by omega]
    have ht := frame_frame b (r+2) z 0 q
    rw [Nat.add_zero] at ht
    unfold A
    rw [← ht]
    simp [frame]
  have hs (q : ℕ) : A (b+r+2) (swapCore b z r) 0 q =
      R (swapCore b z r ++ List.range' (b+r+2) q) := by simp [A,frame]
  induction q with
  | zero => simpa [A, Nat.add_zero] using swap_total h hr
  | succ q ih =>
    have ht := swap_tail h hr
    rw [ho] at ht
    rw [hq, hs, ho] at ih ⊢
    dsimp only [swapCore, List.tail_cons] at ih ht ⊢
    rw [extend_step (a := b+r) (by omega), extend_step (a := b+r+1) (by omega) ((b+r) :: (frame b z r r ++ [b+r,b+r+1]))]
    have hf := first_difference (a := b+r+1) (c := b+r) (b := b+r+2)
      (by omega) (by omega) (frame b z r r ++ [b+r,b+r+1]) (q+1)
    push_cast
    linarith only [ih, ht, hf]

end Rinds
