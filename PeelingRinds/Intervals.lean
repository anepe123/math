module

public import PeelingRinds.Grid
public import PeelingRinds.Ballot

/-!
# Intervals identified by their two margins

A pair (i,j) is located at i from the left and j from the right,
both zero-based. Its physical positions are i and N-1-j.
Interchanging the two margins implements reflection.
-/

@[expose] public section

namespace Rinds

abbrev Edge := ℕ × ℕ

/-- A total indexing operation. We always prove the index is in range. -/
def letter (w : Word) (i : ℕ) := w[i]?.getD 0

theorem letter_eq {w : Word} {i : ℕ} (hi : i < w.length) : letter w i = w[i] := by
  rw [letter, List.getElem?_eq_getElem hi]
  rfl

theorem letter_mem {w : Word} {i : ℕ} (hi : i < w.length) : letter w i ∈ w :=
  (letter_eq hi).symm ▸ List.getElem_mem _

theorem letter_reverse {w : Word} {i : ℕ} (hi : i < w.length) :
    letter w.reverse i = letter w (w.length-1-i) := by
  rw [letter, List.getElem?_reverse hi]
  rfl

theorem letters_range (w : Word) : (List.range w.length).map (letter w) = w := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp only [List.getElem_map, List.getElem_range, letter_eq hi]

def cut (w : Word) (i j : ℕ) := (w.drop i).take (w.length-(i+j))

@[simp] theorem cut_length (w : Word) (i j : ℕ) : (cut w i j).length = w.length-(i+j) := by
  simp only [cut, List.length_take, List.length_drop]
  omega

@[simp] theorem cut_origin (w : Word) : cut w 0 0 = w := by simp [cut]

theorem cut_reverse (w : Word) (i j : ℕ) : cut w.reverse i j = (cut w j i).reverse := by
  unfold cut
  rw [List.length_reverse, List.drop_reverse, List.take_reverse, List.length_take]
  by_cases hj : i+j ≤ w.length
  · rw [show min (w.length-i) w.length - (w.length-(i+j)) = j by omega,
      List.drop_take, show w.length-i-j = w.length-(j+i) by omega]
  · rw [show w.length-(i+j) = 0 by omega, show w.length-(j+i) = 0 by omega]
    simp

theorem cut_letter {w : Word} {i j k : ℕ} (hk : k < w.length-(i+j)) :
    letter (cut w i j) k = letter w (i+k) := by
  simp only [letter, cut, List.getElem?_take, ite_eq_left hk, List.getElem?_drop]

theorem cut_left {w : Word} {i j : ℕ} (h : i+j < w.length) :
    cut w i j = letter w i :: cut w (i+1) j := by
  have hi : i < w.length := by omega
  unfold cut
  rw [List.drop_eq_getElem_cons hi,
    show w.length-(i+j) = w.length-(i+1+j)+1 by omega, List.take_succ_cons, letter_eq hi]

theorem cut_right {w : Word} {i j : ℕ} (h : i+j < w.length) :
    cut w i j = cut w i (j+1) ++ [letter w (w.length-1-j)] := by
  have hx := congrArg List.reverse
    (cut_left (w := w.reverse) (i := j) (j := i) (by simp; omega))
  simpa only [cut_reverse, List.reverse_cons, List.reverse_reverse,
    letter_reverse (show j < w.length by omega)] using hx

theorem cut_ends {w : Word} {i j : ℕ} (h : i+j+2 ≤ w.length) :
    cut w i j = letter w i :: (cut w (i+1) (j+1) ++ [letter w (w.length-1-j)]) := by
  rw [cut_left (by omega), cut_right (by omega)]

def Valid (N : ℕ) (e : Edge) : Prop := e.1 + e.2 + 2 ≤ N

def Hit (w : Word) (e : Edge) : Prop :=
  Valid w.length e ∧ letter w e.1 = letter w (w.length-1-e.2)

instance (N : ℕ) (e : Edge) : Decidable (Valid N e) := by unfold Valid; infer_instance
instance (w : Word) (e : Edge) : Decidable (Hit w e) := by unfold Hit; infer_instance

/-- The overlap at a pair of positions, before multiplying by the
number of ways to reach it. We only use this on matching pairs. -/
def overlap (w : Word) (e : Edge) :=
  common (cut w (e.1+1) e.2) (cut w e.1 (e.2+1))

def weight (e : Edge) : ℤ := C (e.1+e.2) e.1

def cost (w : Word) (e : Edge) : ℤ := weight e * overlap w e

def loss (w : Word) : ℤ := full w.length - R w

theorem weight_nonneg (e : Edge) : 0 ≤ weight e := by unfold weight C; omega
theorem cost_nonneg (w : Word) (e : Edge) : 0 ≤ cost w e :=
  mul_nonneg (weight_nonneg e) (common_nonneg _ _)

theorem Hit.flip {w : Word} {e : Edge} (h : Hit w e) : Hit w.reverse e.swap := by
  rcases h with ⟨hv,he⟩
  unfold Valid at hv
  constructor
  · simp only [Valid, List.length_reverse, Prod.fst_swap, Prod.snd_swap]
    omega
  · simp only [Prod.fst_swap, Prod.snd_swap, List.length_reverse]
    rw [letter_reverse (by omega), letter_reverse (by omega),
      show w.length-1-(w.length-1-e.1) = e.1 by omega]
    exact he.symm

@[simp] theorem hit_flip (w : Word) (e : Edge) : Hit w.reverse e.swap ↔ Hit w e := by
  exact ⟨fun h => by simpa using h.flip, Hit.flip⟩

theorem cost_flip (w : Word) (e : Edge) : cost w.reverse e.swap = cost w e := by
  have hw : weight e.swap = weight e := by
    simp only [weight, C, Prod.fst_swap, Prod.snd_swap, Nat.add_comm e.2 e.1]
    rw [Nat.choose_symm_add]
  rw [cost, hw]
  unfold cost overlap common
  simp only [Prod.fst_swap, Prod.snd_swap, cut_reverse, reads_reverse]
  rw [Finset.inter_comm]

theorem loss_flip (w : Word) : loss w.reverse = loss w := by
  simp [loss, R_reverse]

theorem loss_small {w : Word} (h : w.length ≤ 1) : loss w = 0 := by
  cases w with
  | nil => simp [loss,full]
  | cons a w =>
    have : w = [] := by simp at h; exact h
    simp [this,loss,full]

theorem loss_step {w : Word} {i j : ℕ} (h : i+j+2 ≤ w.length) :
    loss (cut w i j) = loss (cut w (i+1) j) + loss (cut w i (j+1)) +
      if Hit w (i,j) then overlap w (i,j) else 0 := by
  have hL := cut_right (w := w) (i := i+1) (j := j) (by omega)
  have hR := cut_left (w := w) (i := i) (j := j+1) (by omega)
  have hf : full (w.length-(i+j)) =
      full (w.length-(i+1+j)) + full (w.length-(i+(j+1))) := by
    rw [show w.length-(i+j) = (w.length-(i+j+2))+2 by omega,
      show w.length-(i+1+j) = (w.length-(i+j+2))+1 by omega,
      show w.length-(i+(j+1)) = (w.length-(i+j+2))+1 by omega, full_step]
  simp only [loss, cut_length, overlap, Hit, Valid, h, true_and]
  rw [hf, cut_ends h, hL, hR, R_ends]
  ring

end Rinds
