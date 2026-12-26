module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Peeling a row from either end

A reading is the word printed by a sequence of legal moves. The two moves
are allowed to print the same letter. The union below is a **set union**.
There is no instruction history in the objects being counted.
-/

@[expose] public section

namespace Rinds

abbrev Word := List ℕ
abbrev Language := Finset Word

/-- Prefix every word of a language by one symbol. -/
def put (a : ℕ) (s : Language) : Language :=
  s.image (List.cons a)

/-- The language of the first `m` draws. Only `m ≤ w.length` is used. -/
def draws : ℕ → Word → Language
  | 0, _ => {[]}
  | m + 1, w =>
    put (w.headD 0) (draws m w.tail) ∪
    put (w.getLastD 0) (draws m w.dropLast)

/-- All distinct complete readings of a word. -/
def reads (w : Word) : Language := draws w.length w

/-- Integer-valued to permit signed differences of counts. -/
def R (w : Word) : ℤ := (reads w).card

def common (u v : Word) : ℤ := ((reads u ∩ reads v).card : ℤ)

@[simp] theorem mem_put {x a : ℕ} {l : Word} {s : Language} :
    x :: l ∈ put a s ↔ x = a ∧ l ∈ s := by
  simp [put, eq_comm, and_comm]

@[simp] theorem nil_not_mem_put {a : ℕ} {s : Language} : [] ∉ put a s := by
  simp [put]

@[simp] theorem card_put (a : ℕ) (s : Language) : (put a s).card = s.card := by
  exact Finset.card_image_of_injective s (fun _ _ h => (List.cons.inj h).2)

theorem put_inter (a : ℕ) (s t : Language) :
    put a s ∩ put a t = put a (s ∩ t) := by
  ext l
  cases l <;> simp
  tauto

@[simp] theorem reads_nil : reads [] = {[]} := rfl
@[simp] theorem reads_single (a : ℕ) : reads [a] = {[a]} := by
  simp [reads, draws, put]

@[simp] theorem R_nil : R [] = 1 := by simp [R]
@[simp] theorem R_single (a : ℕ) : R [a] = 1 := by simp [R]
@[simp] theorem common_self (w : Word) : common w w = R w := by simp [common, R]
theorem common_comm (u v : Word) : common u v = common v u := by
  simp [common, Finset.inter_comm]

theorem reads_ends (a b : ℕ) (w : Word) :
    reads (a :: (w ++ [b])) = put a (reads (w ++ [b])) ∪ put b (reads (a :: w)) := by
  have h₁ : (a :: (w ++ [b])).getLastD 0 = b := List.getLastD_concat (l := a :: w)
  have h₂ : (a :: (w ++ [b])).dropLast = a :: w := List.dropLast_concat (l₁ := a :: w)
  unfold reads
  rw [List.length_cons, draws, List.headD_cons, List.tail_cons, h₁, h₂]
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]

theorem R_ends (a b : ℕ) (w : Word) :
    R (a :: (w ++ [b])) = R (w ++ [b]) + R (a :: w) -
      if a = b then common (w ++ [b]) (a :: w) else 0 := by
  unfold R
  rw [reads_ends]
  have hu := Finset.card_union_add_card_inter (put a (reads (w ++ [b]))) (put b (reads (a :: w)))
  rw [card_put, card_put] at hu
  split
  · subst b
    rw [put_inter, card_put] at hu
    unfold common
    omega
  · rename_i h
    have he : put a (reads (w ++ [b])) ∩ put b (reads (a :: w)) = ∅ := by
      ext l
      cases l <;> simp
      grind
    rw [he, Finset.card_empty] at hu
    omega

theorem R_ne {a b : ℕ} (hne : a ≠ b) (w : Word) :
    R (a :: (w ++ [b])) = R (w ++ [b]) + R (a :: w) := by
  simp only [R_ends, ite_eq_right hne, sub_zero]

theorem R_same (a : ℕ) (w : Word) :
    R (a :: (w ++ [a])) = R (w ++ [a]) + R (a :: w) - common (w ++ [a]) (a :: w) := by
  rw [R_ends, ite_eq_left rfl]

theorem common_nonneg (u v : Word) : 0 ≤ common u v := by
  unfold common
  omega

/-- An induction principle adapted to peeling, including both base cases. -/
theorem ends_induction {P : Word → Prop} (hn : P []) (hs : ∀ a, P [a])
    (step : ∀ a b w, P (a :: w) → P (w ++ [b]) → P (a :: (w ++ [b]))) :
    ∀ l, P l := by
  intro l
  induction l using WellFounded.induction (measure List.length).wf with
  | h l ih =>
    cases l with
    | nil => exact hn
    | cons a t =>
      obtain ⟨u, rfl⟩ : ∃ u, t = u.reverse := ⟨t.reverse, by simp⟩
      cases u with
      | nil => exact hs a
      | cons b v =>
        rw [List.reverse_cons]
        apply step
        · apply ih
          change (a :: v.reverse).length < (a :: (b :: v).reverse).length
          simp
        · apply ih
          change (v.reverse ++ [b]).length < (a :: (b :: v).reverse).length
          simp

theorem reads_reverse (w : Word) : reads w.reverse = reads w := by
  induction w using ends_induction with
  | hn => rfl
  | hs a => simp
  | step a b w l r =>
    rw [List.reverse_cons, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons_append, reads_ends, reads_ends]
    rw [List.reverse_cons] at l
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at r
    rw [l, r, Finset.union_comm]

theorem reads_map (f : ℕ → ℕ) (w : Word) :
    reads (w.map f) = (reads w).image (List.map f) := by
  induction w using ends_induction with
  | hn => simp
  | hs a => simp
  | step a b w l r =>
    rw [List.map_cons, List.map_append, List.map_singleton, reads_ends, reads_ends]
    rw [List.map_cons] at l
    rw [List.map_append, List.map_singleton] at r
    rw [l, r, Finset.image_union]
    simp only [put, Finset.image_image, Function.comp_def, List.map_cons]

theorem R_map_le (f : ℕ → ℕ) (w : Word) : R (w.map f) ≤ R w := by
  unfold R
  rw [reads_map]
  exact_mod_cast Finset.card_image_le

theorem R_map (f : ℕ → ℕ) (hf : Function.Injective f) (w : Word) :
    R (w.map f) = R w := by
  unfold R
  rw [reads_map, Finset.card_image_of_injective]
  exact List.map_injective_iff.mpr hf

theorem R_reverse (w : Word) : R w.reverse = R w := by
  unfold R
  rw [reads_reverse]

end Rinds
