module

public import PeelingRinds.Words

/-!
# Intersections and independent blocks

These lemmas operate directly on languages of readings. In particular,
changing a disjoint right block to another of the same length preserves
the gain from replacing the left block.
-/

@[expose] public section

namespace Rinds

/-- Distinct ends, with their order interchanged on the second row. -/
theorem common_cross {a b : ℕ} (hne : a ≠ b) (u v : Word) :
    common (a :: (u ++ [b])) (b :: (v ++ [a])) =
      common (u ++ [b]) (b :: v) + common (a :: u) (v ++ [a]) := by
  have he : reads (a :: (u ++ [b])) ∩ reads (b :: (v ++ [a])) =
      put a (reads (u ++ [b]) ∩ reads (b :: v)) ∪
      put b (reads (a :: u) ∩ reads (v ++ [a])) := by
    rw [reads_ends, reads_ends]
    ext l
    cases l <;> simp
    grind
  have hd (s t : Language) : Disjoint (put a s) (put b t) := by
    rw [Finset.disjoint_left]
    intro l
    cases l <;> simp
    grind
  unfold common
  rw [he, Finset.card_union_of_disjoint (hd _ _), card_put, card_put, Int.natCast_add]

/-- The only possible common first letter is the exterior letter `b`. -/
theorem common_outer {a b c : ℕ} (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c)
    (u v : Word) :
    common (a :: (u ++ [b])) (b :: (v ++ [c])) = common (a :: u) (v ++ [c]) := by
  have he : reads (a :: (u ++ [b])) ∩ reads (b :: (v ++ [c])) =
      put b (reads (a :: u) ∩ reads (v ++ [c])) := by
    rw [reads_ends, reads_ends]
    ext l
    cases l <;> simp
    grind
  unfold common
  rw [he, card_put]

theorem common_wrap {a b c : ℕ} (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c) (u : Word) :
    common ((a :: (u ++ [c])) ++ [b]) (b :: (a :: (u ++ [c]))) = R (a :: (u ++ [c])) := by
  simpa only [List.cons_append, common_self] using common_outer hab hcb hac (u ++ [c]) (a :: u)

theorem R_positive (w : Word) : 0 < R w := by
  have h : (reads w).Nonempty := by
    induction w using ends_induction with
    | hn => simp
    | hs a => simp
    | step a b w _ ih =>
      obtain ⟨v, h⟩ := ih
      rw [reads_ends]
      exact ⟨a :: v, Finset.mem_union_left _ (mem_put.mpr ⟨rfl,h⟩)⟩
  unfold R
  exact_mod_cast Finset.card_pos.mpr h

def Below (k : ℕ) (w : Word) := ∀ a ∈ w, a < k
def Above (k : ℕ) (w : Word) := ∀ a ∈ w, k ≤ a

def OnSide (P : ℕ → Prop) (w : Word) := ∀ a ∈ w, P a

theorem right_independent (P : ℕ → Prop) (x y u v : Word)
    (hx : OnSide P x) (hy : OnSide P y)
    (hu : OnSide (fun i => ¬ P i) u) (hv : OnSide (fun i => ¬ P i) v)
    (hxy : x.length = y.length) (huv : u.length = v.length) :
    R (x ++ u) - R (y ++ u) = R (x ++ v) - R (y ++ v) := by
  induction h : x.length + u.length using Nat.strong_induction_on generalizing x y u v with
  | ind n ih =>
    cases x with
    | nil =>
      have : y = [] := List.length_eq_zero_iff.mp hxy.symm
      simp [this]
    | cons a x =>
      cases y with
      | nil => simp at hxy
      | cons b y =>
        obtain ⟨s, rfl⟩ : ∃ s, u = s.reverse := ⟨u.reverse, by simp⟩
        obtain ⟨t, rfl⟩ : ∃ t, v = t.reverse := ⟨v.reverse, by simp⟩
        cases s with
        | nil =>
          simp at huv
          have : t = [] := List.length_eq_zero_iff.mp huv.symm
          simp [this]
        | cons c s =>
          cases t with
          | nil => simp at huv
          | cons d t =>
            simp only [List.reverse_cons] at *
            simp only [OnSide, List.forall_mem_cons] at hx hy
            simp only [OnSide, List.forall_mem_append, List.forall_mem_singleton] at hu hv
            have l := ih (x.length + (s.reverse ++ [c]).length) (by simp at h ⊢; omega)
              x y (s.reverse ++ [c]) (t.reverse ++ [d]) hx.2 hy.2
              (by simpa only [OnSide, List.forall_mem_append, List.forall_mem_singleton] using hu) (by simpa only [OnSide, List.forall_mem_append, List.forall_mem_singleton] using hv)
              (by simpa using hxy) huv rfl
            have r := ih ((a :: x).length + s.reverse.length) (by simp at h ⊢; omega)
              (a :: x) (b :: y) s.reverse t.reverse
              (by simpa [OnSide] using hx) (by simpa [OnSide] using hy) hu.1 hv.1 hxy
              (by simpa using huv) rfl
            simp only [List.cons_append, ← List.append_assoc] at r ⊢
            rw [R_ne (show a ≠ c from fun h => hu.2 (h ▸ hx.1)),
                R_ne (show b ≠ c from fun h => hu.2 (h ▸ hy.1)),
                R_ne (show a ≠ d from fun h => hv.2 (h ▸ hx.1)),
                R_ne (show b ≠ d from fun h => hv.2 (h ▸ hy.1))]
            simp only [List.append_assoc] at *
            omega

end Rinds
