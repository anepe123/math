module

public import PeelingRinds.Pairs

/-!
# Overlap profiles for a nested run

An inner word z is held fixed. With a fresh list u, compare z ++ u to
reverse u ++ z. For a tied pair, u consists just of the tied symbol.
If z itself has matching endpoints the extended comparison reduces to
one more entry of the *inner* profile. This is the reason a short list
of integers suffices at each search node.
-/

@[expose] public section

namespace Rinds

def inner (w : Word) (e : Edge) := cut w (e.1+1) (e.2+1)
def inside (e : Edge) : Edge := (e.1+1,e.2+1)
def width (N : ℕ) (e : Edge) := N-(e.1+e.2+2)

@[simp] theorem inner_length (w : Word) (e : Edge) :
    (inner w e).length = width w.length e := by
  rw [inner, cut_length, width]
  omega

def both (z u : Word) := common (z ++ u) (u.reverse ++ z)
def Fresh (z u : Word) : Prop := u.Nodup ∧ ∀ x ∈ z, x ∉ u

theorem Hit.overlap_eq {w : Word} {e : Edge} (he : Hit w e) :
    overlap w e = both (inner w e) [letter w e.1] := by
  have hv := he.1
  unfold Valid at hv
  unfold overlap
  rw [cut_right (by omega), cut_left (i := e.1) (j := e.2+1) (by omega), ← he.2]
  simp [both,inner]

theorem Hit.inner_eq {w : Word} {e : Edge} (he : Hit w (inside e)) :
    inner w e = letter w (inside e).1 ::
      (inner w (inside e) ++ [letter w (inside e).1]) := by
  have hv := he.1
  unfold Valid at hv
  change cut w (inside e).1 (inside e).2 = _
  rw [cut_ends hv, ← he.2]
  rfl

theorem inner_open {w : Word} {e : Edge} (hl : 2 ≤ width w.length e)
    (hn : ¬ Hit w (inside e)) : OpenCore (inner w e) := by
  have hv : Valid w.length (inside e) := by
    simp only [inside, Valid, width] at *
    omega
  refine ⟨letter w (inside e).1,letter w (w.length-1-(inside e).2),inner w (inside e),
    cut_ends hv, fun he => hn ⟨hv,he⟩⟩

theorem fresh_one {x : ℕ} {z : Word} (hx : x ∉ z) : Fresh z [x] := by
  exact ⟨by simp, fun y hy => by simp; exact fun h => hx (h ▸ hy)⟩

@[simp] theorem both_nil (z : Word) : both z [] = R z := by simp [both]

theorem both_short {z u : Word} (hz : z.length ≤ 1) (hu : Fresh z u) :
    both z u = full (z.length+u.length) := by
  have hn : z.Nodup ∧ z.reverse = z := by
    cases z with
    | nil => simp
    | cons x z =>
      have he : z = [] := by simpa using hz
      simp [he]
  have hd : (z ++ u).Nodup := List.nodup_append.mpr
    ⟨hn.1, hu.1, fun a ha b hb he => hu.2 a ha (he.symm ▸ hb)⟩
  have h : u.reverse ++ z = (z ++ u).reverse := by rw [List.reverse_append, hn.2]
  unfold both
  rw [h]
  have he : common (z ++ u) (z ++ u).reverse = R (z ++ u) := by
    unfold common R
    rw [reads_reverse, Finset.inter_self]
  rw [he, R_distinct hd, List.length_append]

theorem both_open {z u : Word} (hz : OpenCore z) (hu : Fresh z u) : both z u = R z := by
  obtain ⟨a,c,t,rfl,hac⟩ := hz
  obtain ⟨v,rfl⟩ : ∃ v, u = v.reverse := ⟨u.reverse, by simp⟩
  induction v with
  | nil => simp
  | cons b v ih =>
    have ha := hu.2 a (by simp)
    have hc := hu.2 c (by simp)
    have hab : a ≠ b := fun he => ha (by simp [he])
    have hcb : c ≠ b := fun he => hc (by simp [he])
    have ht : Fresh (a :: (t ++ [c])) v.reverse := by
      refine ⟨?_, fun x hx h => hu.2 x hx (by simp [List.mem_reverse.mp h])⟩
      have h := hu.1
      rw [List.reverse_cons] at h
      exact (List.nodup_append.mp h).1
    have h := common_outer hab hcb hac ((t ++ [c]) ++ v.reverse) (v ++ a :: t)
    have he : both (a :: (t ++ [c])) (b :: v).reverse =
        both (a :: (t ++ [c])) v.reverse := by
      simpa [both] using h
    exact he.trans (ih ht)

theorem both_closed {a b : ℕ} (hab : a ≠ b) (t u : Word) :
    both (a :: (t ++ [a])) (u ++ [b]) =
      both (a :: (t ++ [a])) u + both t (a :: (u ++ [b])) := by
  have h := common_cross hab ((t ++ [a]) ++ u) (u.reverse ++ a :: t)
  simpa [both, add_comm] using h

theorem Fresh.extend {a b : ℕ} {t u : Word} (hu : Fresh (a :: (t ++ [a])) (u ++ [b]))
    (ha : a ∉ t) : Fresh t (a :: (u ++ [b])) := by
  refine ⟨List.nodup_cons.mpr ⟨hu.2 a (by simp),hu.1⟩, ?_⟩
  intro x hx h
  rcases List.mem_cons.mp h with he | h
  · exact ha (he ▸ hx)
  · exact hu.2 x (by simp [hx]) h

theorem Fresh.dropEnd {z u : Word} {b : ℕ} (hu : Fresh z (u ++ [b])) : Fresh z u :=
  ⟨(List.nodup_append.mp hu.1).1,fun x hx h => hu.2 x hx (List.mem_append_left _ h)⟩

end Rinds
