module

public import PeelingRinds.Intervals

/-!
# Decomposing a deficit into weighted collisions

The contribution of a fixed pair at a subinterval is a translated
binomial coefficient times its local overlap. The formula is proved for
every subinterval because the finite search reuses it for nested pairs.
-/

@[expose] public section

namespace Rinds

/-- Each pair is listed once. The input may be an arbitrary word. -/
structure Complete (w : Word) (es : List Edge) : Prop where
  nodup : es.Nodup
  mem : ∀ e, e ∈ es ↔ Hit w e

def ways (i j : ℕ) (e : Edge) : ℤ :=
  if i ≤ e.1 ∧ j ≤ e.2 then weight (e.1-i, e.2-j) else 0

def part (w : Word) (i j : ℕ) (e : Edge) := ways i j e * overlap w e

theorem ways_step (i j : ℕ) (e : Edge) :
    ways i j e = ways (i+1) j e + ways i (j+1) e +
      if e = (i,j) then 1 else 0 := by
  obtain ⟨x,y⟩ := e
  by_cases h : i ≤ x ∧ j ≤ y
  · rcases lt_or_eq_of_le h.1 with hi|hi <;>
      rcases lt_or_eq_of_le h.2 with hj|hj
    · have he : (x,y) ≠ (i,j) := by simp; omega
      simp only [ways, h, ↓reduceIte, Nat.succ_le_of_lt hi, Nat.succ_le_of_lt hj,
        and_self, he, add_zero, weight]
      rw [show x-i+(y-j) = x-(i+1)+(y-j)+1 by omega,
        show x-i = x-(i+1)+1 by omega, C_pascal]
      rw [show x-(i+1)+1+(y-(j+1)) = x-(i+1)+(y-j) by omega]
    · subst y
      simp [ways, weight, hi.le, hi.ne', Nat.succ_le_of_lt hi]
    · subst x
      simp [ways, weight, hj.le, hj.ne', Nat.succ_le_of_lt hj]
    · subst x
      subst y
      simp [ways, weight]
  · have hn : (x,y) ≠ (i,j) := by simp; omega
    have h₁ : ¬(i+1 ≤ x ∧ j ≤ y) := by omega
    have h₂ : ¬(i ≤ x ∧ j+1 ≤ y) := by omega
    simp [ways, h, h₁, h₂, hn]

theorem parts_step (w : Word) (i j : ℕ) {es : List Edge} (hd : es.Nodup) :
    (es.map (part w i j)).sum =
      (es.map (part w (i+1) j)).sum + (es.map (part w i (j+1))).sum +
        if (i,j) ∈ es then overlap w (i,j) else 0 := by
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨he,hd⟩ := List.nodup_cons.mp hd
    simp only [List.map_cons, List.sum_cons, ih hd, List.mem_cons]
    unfold part
    rw [ways_step i j e]
    by_cases heq : e = (i,j)
    · subst e
      simp only [he, ↓reduceIte, true_or]
      ring
    · simp only [heq, ne_comm.mp heq, ↓reduceIte, false_or]
      ring

theorem parts_zero {w : Word} {i j : ℕ} (h : w.length ≤ i+j+1)
    {es : List Edge} (hv : ∀ e ∈ es, Hit w e) :
    (es.map (part w i j)).sum = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := (hv _ (List.mem_cons_self ..)).1
    unfold Valid at he
    have hx : ¬(i ≤ e.1 ∧ j ≤ e.2) := by omega
    rw [List.map_cons, List.sum_cons, ih (fun f hf => hv f (List.mem_cons_of_mem _ hf))]
    simp [part, ways, hx]

theorem loss_cut {w : Word} {es : List Edge} (h : Complete w es) (i j : ℕ) :
    loss (cut w i j) = (es.map (part w i j)).sum := by
  induction hd : w.length-(i+j) using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    by_cases hl : i+j+2 ≤ w.length
    · rw [loss_step hl, parts_step w i j h.nodup,
        ih (w.length-(i+1+j)) (by omega) (i+1) j rfl,
        ih (w.length-(i+(j+1))) (by omega) i (j+1) rfl]
      simp only [h.mem]
    · rw [loss_small (by rw [cut_length]; omega), parts_zero (by omega)
        (fun e he => (h.mem e).mp he)]

/-- The weighted loss formula. This is equation (1) of the note. -/
theorem loss_formula {w : Word} {es : List Edge} (h : Complete w es) :
    loss w = (es.map (cost w)).sum := by
  have ht := loss_cut h 0 0
  rw [cut_origin] at ht
  have heq : part w 0 0 = cost w := by
    funext e
    simp [part, ways, cost]
  rwa [heq] at ht

theorem sum_cost_nonneg (w : Word) (es : List Edge) : 0 ≤ (es.map (cost w)).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons, List.sum_cons]
    exact add_nonneg (cost_nonneg w e) ih

theorem Complete.flip {w : Word} {es : List Edge} (h : Complete w es) :
    Complete w.reverse (es.map Prod.swap) := by
  refine ⟨h.nodup.map (fun _ _ he => by simpa using congrArg Prod.swap he), ?_⟩
  intro e
  rw [List.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ((h.mem _).mp hx).flip
  · intro he
    exact ⟨e.swap, (h.mem _).mpr (by simpa using he.flip), by simp⟩

end Rinds
