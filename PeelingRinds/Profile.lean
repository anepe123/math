module

public import PeelingRinds.Isolation

/-!
# Storing a finite overlap profile

A table for (i,j) needs the values at lengths 0 through i+1. If the
immediately nested edge exists, its table goes up to i+2, precisely
enough for the last addition. No extrapolation is made at the boundary.
-/

@[expose] public section

namespace Rinds

abbrev Profile := List ℤ

/-- A prefix sum including the initial value. -/
def accumulate (s : ℤ) : List ℤ → List ℤ
  | [] => [s]
  | a :: xs => s :: accumulate (s+a) xs

theorem accumulate_zero (s : ℤ) (xs : Profile) : (accumulate s xs)[0]? = some s := by
  cases xs <;> rfl

theorem accumulate_next {xs : Profile} {i : ℕ} {x : ℤ} (hx : xs[i]? = some x) (s : ℤ) :
    (accumulate s xs)[i+1]? = (accumulate s xs)[i]?.map (· + x) := by
  induction i generalizing xs s with
  | zero =>
    cases xs with
    | nil => simp at hx
    | cons a xs =>
      simp at hx
      subst a
      rw [accumulate, List.getElem?_cons_succ, accumulate_zero]
      rfl
  | succ i ih =>
    cases xs with
    | nil => simp at hx
    | cons a xs =>
      rw [List.getElem?_cons_succ] at hx
      exact ih hx (s+a)

def buildProfile (m i : ℕ) (score : ℤ) (sub : Option Profile) : Profile :=
  if m ≤ 1 then (List.range (i+2)).map (fun n => full (m+n))
  else match sub with
    | none => List.replicate (i+2) score
    | some prev => accumulate score (prev.drop 2)

def Sound (z : Word) (i : ℕ) (v : Profile) : Prop :=
  ∀ u : Word, u.length ≤ i+1 → Fresh z u → v[u.length]? = some (both z u)

theorem sound_accumulate {x i : ℕ} {t : Word} (hx : x ∉ t)
    {v : Profile} (hv : Sound t (i+1) v) :
    Sound (x :: (t ++ [x])) i (accumulate (R (x :: (t ++ [x]))) (v.drop 2)) := by
  intro u hl hu
  obtain ⟨u,rfl⟩ : ∃ a, u = a.reverse := ⟨u.reverse, by simp⟩
  induction u with
  | nil => simp [accumulate_zero]
  | cons a u ih =>
    rw [List.reverse_cons] at hl hu ⊢
    rw [List.length_append, List.length_singleton] at hl ⊢
    have he : x ≠ a := fun he => hu.2 x (by simp) (by simp [he])
    have hp := hv (x :: (u.reverse ++ [a])) (by
      simp only [List.length_cons, List.length_append, List.length_nil]
      omega) (hu.extend hx)
    have hk : (v.drop 2)[u.reverse.length]? = some (both t (x :: (u.reverse ++ [a]))) := by
      rw [List.getElem?_drop, show 2+u.reverse.length = (x :: (u.reverse ++ [a])).length
        by simp; omega]
      exact hp
    rw [accumulate_next hk, ih (by omega) hu.dropEnd, both_closed he]
    rfl

theorem build_sound {n : ℕ} {w : Word} (hw : Legal n w) (e : Edge)
    {sub : Option Profile} (h₀ : sub = none → ¬ Hit w (inside e))
    (h₁ : ∀ v, sub = some v → Hit w (inside e) ∧
      Sound (inner w (inside e)) (e.1+1) v) :
    Sound (inner w e) e.1 (buildProfile (width w.length e) e.1 (R (inner w e)) sub) := by
  unfold buildProfile
  split
  · rename_i h
    intro u hl hu
    rw [List.getElem?_map, List.getElem?_range (by omega),
      both_short (by simpa using h) hu, inner_length]
    rfl
  · cases sub with
    | none =>
      intro u hl hu
      rw [both_open (inner_open (by omega) (h₀ rfl)) hu]
      simp [show u.length < e.1+2 by omega]
    | some v =>
      obtain ⟨he,hv⟩ := h₁ v rfl
      rw [he.inner_eq]
      exact sound_accumulate (hw.inner_fresh he) hv

/-- The value needed for the edge itself. -/
def amount (v : Profile) : ℤ := v[1]?.getD 0

theorem Sound.amount_eq {n : ℕ} {w : Word} (hw : Legal n w) {e : Edge}
    (he : Hit w e) {v : Profile} (hv : Sound (inner w e) e.1 v) :
    amount v = overlap w e := by
  have h := hv [letter w e.1] (by simp) (fresh_one (hw.inner_fresh he))
  rw [← he.overlap_eq, List.length_singleton] at h
  rw [amount, h]
  rfl

end Rinds
