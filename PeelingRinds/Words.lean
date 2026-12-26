module

public import PeelingRinds.Basic

/-!
# The balanced two-block pattern

The benchmark is the symmetric extension of the ten-pair example printed
by R. K. Guy in the December 1987 Monthly, p. 964. The definitions here
are the precise scope of all the theorems about the historical pattern.
-/

@[expose] public section

namespace Rinds

/-- Legal rows are permutations of two copies of 0, ..., n-1. -/
def Legal (n : ℕ) (w : Word) : Prop :=
  w.Perm (List.range n ++ List.range n)

theorem Legal.length {n : ℕ} {w : Word} (h : Legal n w) : w.length = 2*n := by
  have := List.Perm.length_eq h
  simpa [two_mul] using this

theorem Legal.mem {n a : ℕ} {w : Word} (h : Legal n w) : a ∈ w ↔ a < n := by
  rw [List.Perm.mem_iff h]
  simp

theorem Legal.count {n : ℕ} {w : Word} (h : Legal n w) (a : ℕ) :
    w.count a = if a < n then 2 else 0 := by
  rw [List.Perm.count_eq h a, List.count_append, List.count_range]
  split <;> rfl

/-- Add p descending and q ascending exterior labels, starting at b. -/
def frame (b : ℕ) (z : Word) (p q : ℕ) : Word :=
  (List.range' b p).reverse ++ z ++ List.range' b q

@[simp] theorem frame_zero (b : ℕ) (z : Word) : frame b z 0 0 = z := by simp [frame]

theorem frame_left (b : ℕ) (z : Word) (p q : ℕ) :
    frame b z (p+1) q = (b+p) :: frame b z p q := by
  simp [frame, List.range'_1_concat (s := b) (n := p)]

theorem frame_right (b : ℕ) (z : Word) (p q : ℕ) :
    frame b z p (q+1) = frame b z p q ++ [b+q] := by
  simp [frame, List.range'_1_concat (s := b) (n := q)]

theorem frame_frame (b r : ℕ) (z : Word) (p q : ℕ) :
    frame (b+r) (frame b z r r) p q = frame b z (r+p) (r+q) := by
  have app (i : ℕ) : List.range' b (r+i) = List.range' b r ++ List.range' (b+r) i := by
    simp
  simp only [frame, app, List.reverse_append, List.append_assoc]

theorem Legal.frame {b : ℕ} {w : Word} (hw : Legal b w) (s : ℕ) :
    Legal (b+s) (Rinds.frame b w s s) := by
  unfold Legal Rinds.frame
  rw [List.range_add, ← List.range'_eq_map_range, List.perm_iff_count]
  intro a
  simp only [List.count_append, List.count_reverse, hw.count, List.count_range]
  split <;> omega

def core : Word := [1,2,0,0,1,2]
def block (k : ℕ) : Word := frame 3 core (k-3) (k-3)
def old : Word := block 9
def new : Word := [7,8,6,5,4,3,1,2,0,0,1,2,3,4,5,6,7,8]
def shifted (k : ℕ) : Word := frame 9 new (k-9) (k-9)

/-- The larger block goes on the left. The reflected right block uses fresh labels. -/
def half (n : ℕ) : ℕ := (n+1)/2
def rightBlock (n : ℕ) : Word :=
  ((block (n-half n)).map (half n + ·)).reverse
def reference (n : ℕ) : Word := block (half n) ++ rightBlock n
def challenger (n : ℕ) : Word := shifted (half n) ++ rightBlock n

/-- The arrangement from Guy's ten-pair example, including the printed labels. -/
example : reference 10 = [4,3,1,2,0,0,1,2,3,4,9,8,7,6,5,5,7,6,8,9] := by decide

theorem old_frame {k : ℕ} (hk : 9 ≤ k) :
    block k = frame 9 old (k-9) (k-9) := by
  change frame 3 core (k-3) (k-3) = frame (3+6) (frame 3 core 6 6) (k-9) (k-9)
  rw [frame_frame]
  congr 1 <;> omega

theorem legal_block {k : ℕ} (hk : 3 ≤ k) : Legal k (block k) := by
  have h : Legal 3 core := by unfold Legal; decide
  simpa only [block, show 3 + (k-3) = k by omega] using h.frame (k-3)

theorem legal_shifted {k : ℕ} (hk : 9 ≤ k) : Legal k (shifted k) := by
  have h : Legal 9 new := by unfold Legal; decide
  simpa only [shifted, show 9 + (k-9) = k by omega] using h.frame (k-9)

theorem legal_join {n : ℕ} (hn : 8 ≤ n) {w : Word} (hw : Legal (half n) w) :
    Legal n (w ++ rightBlock n) := by
  have h₁ : 3 ≤ n - half n := by unfold half; omega
  have h₂ : half n + (n - half n) = n := by unfold half; omega
  have hr := (List.reverse_perm _).trans (List.Perm.map (half n + ·) (legal_block h₁))
  have h := List.Perm.append hw hr
  apply h.trans
  rw [List.map_append, List.perm_iff_count]
  intro x
  have he : List.range n =
      List.range (half n) ++ (List.range (n - half n)).map (half n + ·) := by
    rw [← List.range_add, h₂]
  rw [he]
  simp only [List.count_append]
  omega

theorem legal_reference {n : ℕ} (hn : 8 ≤ n) : Legal n (reference n) :=
  legal_join hn (legal_block (by unfold half; omega))

theorem legal_challenger {n : ℕ} (hn : 17 ≤ n) : Legal n (challenger n) :=
  legal_join (by omega) (legal_shifted (by unfold half; omega))

def Optimal (n : ℕ) (w : Word) : Prop := Legal n w ∧ ∀ v, Legal n v → R v ≤ R w

/-- The universal conjecture for the balanced extension specified above. -/
def Conjecture : Prop := ∀ n : ℕ, 8 ≤ n → Optimal n (reference n)

end Rinds
