module

public import PeelingRinds.Counting

/-!
# Reflected frames

The profiles count one framed row (`A`), the intersection with the
transposed frame (`I`), and the readings exclusive to the first row (`J`).
The core need not be palindromic.
-/

@[expose] public section

namespace Rinds

def A (b : ℕ) (z : Word) (p q : ℕ) : ℤ := R (frame b z p q)
def I (b : ℕ) (z : Word) (p q : ℕ) : ℤ :=
  common (frame b z p q) (frame b z q p)
def J (b : ℕ) (z : Word) (p q : ℕ) : ℤ := A b z p q - I b z p q

variable {b : ℕ} {z : Word} {p q : ℕ}

theorem I_symm (b : ℕ) (z : Word) (p q : ℕ) : I b z p q = I b z q p :=
  common_comm _ _

@[simp] theorem I_diag (b : ℕ) (z : Word) (p : ℕ) : I b z p p = A b z p p :=
  common_self _

@[simp] theorem J_diag (b : ℕ) (z : Word) (p : ℕ) : J b z p p = 0 := by simp [J]

theorem A_step (b : ℕ) (z : Word) (h : p ≠ q) :
    A b z (p+1) (q+1) = A b z p (q+1) + A b z (p+1) q := by
  unfold A
  rw [frame_left, frame_right, R_ne (by omega), frame_left]

theorem I_step (b : ℕ) (z : Word) (h : p ≠ q) :
    I b z (p+1) (q+1) = I b z p (q+1) + I b z (p+1) q := by
  unfold I
  simp only [frame_left, frame_right]
  exact common_cross (by omega) _ _

theorem J_step (b : ℕ) (z : Word) (h : p ≠ q) :
    J b z (p+1) (q+1) = J b z p (q+1) + J b z (p+1) q := by
  unfold J
  rw [A_step b z h, I_step b z h]
  ring

theorem A_diag (b : ℕ) (z : Word) (p : ℕ) :
    A b z (p+1) (p+1) = A b z p (p+1) + J b z (p+1) p := by
  unfold J A I
  simp only [frame_left, frame_right]
  rw [R_same, common_comm]
  ring

/-- A row of length at least two with distinct endpoints. -/
def OpenCore (z : Word) : Prop := ∃ a c u, z = a :: (u ++ [c]) ∧ a ≠ c

theorem I_axis (hf : Below b z) (hz : OpenCore z) (q : ℕ) :
    I b z 0 q = R z := by
  obtain ⟨a,c,u,rfl,hac⟩ := hz
  have ha := hf a (by simp)
  have hc := hf c (by simp)
  induction q with
  | zero => simp [A]
  | succ q ih =>
    unfold I at *
    rw [frame_right, frame_left]
    have h₁ : frame b (a :: (u ++ [c])) 0 q = a :: ((u ++ [c]) ++ List.range' b q) :=
      by simp [frame]
    have h₂ : frame b (a :: (u ++ [c])) q 0 = ((List.range' b q).reverse ++ a :: u) ++ [c] :=
      by simp [frame]
    rw [h₁, h₂] at ih ⊢
    rw [List.cons_append, common_outer (by omega) (by omega) hac]
    exact ih

theorem frame_reverse (b : ℕ) (z : Word) (p q : ℕ) :
    (frame b z p q).reverse = frame b z.reverse q p := by
  simp [frame]

theorem R_frame_map (p q : ℕ) (f : ℕ → ℕ) (hi : Function.Injective f)
    (hf : ∀ i, b ≤ i → f i = i) :
    A b (z.map f) p q = A b z p q := by
  have h (n : ℕ) : (List.range' b n).map f = List.range' b n := by
    exact (List.map_congr_left (g := id)
      (fun x hx => hf x (List.mem_range'_1.mp hx).1)).trans (List.map_id _)
  unfold A
  rw [← R_map f hi (frame b z p q)]
  simp only [frame, List.map_append, List.map_reverse, h]

/-- Reversal up to relabelling, fixing future frame letters. -/
def Reflects (b : ℕ) (z : Word) : Prop :=
  ∃ f : ℕ → ℕ, Function.Injective f ∧ (∀ i, b ≤ i → f i = i) ∧ z.reverse = z.map f

theorem Reflects.symm (hz : Reflects b z) (p q : ℕ) : A b z p q = A b z q p := by
  obtain ⟨f,hi,hf,he⟩ := hz
  unfold A
  rw [← R_reverse, frame_reverse, he]
  exact R_frame_map _ _ f hi hf

theorem Reflects.jsymm (hz : Reflects b z) (p q : ℕ) : J b z p q = J b z q p := by
  unfold J
  rw [hz.symm p q, I_symm]

theorem Reflects.frame (hz : Reflects b z) (r : ℕ) :
    Reflects (b+r) (Rinds.frame b z r r) := by
  obtain ⟨f,hi,hf,he⟩ := hz
  refine ⟨f,hi, fun i h => hf i (by omega), ?_⟩
  have h : (List.range' b r).map f = List.range' b r := by
    exact (List.map_congr_left (g := id)
      (fun x hx => hf x (List.mem_range'_1.mp hx).1)).trans (List.map_id _)
  rw [frame_reverse, he]
  simp only [Rinds.frame, List.map_append, List.map_reverse, h]

end Rinds
