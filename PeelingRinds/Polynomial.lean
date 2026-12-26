module

public import PeelingRinds.Barrier
public import PeelingRinds.Overlap

/-!
# Bounds along a fresh edge

Appending t distinct new symbols to a fixed d-letter word loses at
most a constant times choose(t+d,d) readings. The same bound holds
for the intersection with the transposed row if the core is not a
palindrome and no symbol occurs more than twice. These bounds are
uniform in the choice of the fresh alphabet.
-/

@[expose] public section

namespace Rinds

def PairedAtMost (z : Word) := ∀ a : ℕ, z.count a ≤ 2

theorem Legal.pairedAtMost {n : ℕ} {w : Word} (h : Legal n w) : PairedAtMost w := by
  intro a
  rw [h.count a]
  split <;> omega

theorem PairedAtMost.reverse {z : Word} (h : PairedAtMost z) : PairedAtMost z.reverse := by
  intro a
  rw [List.count_reverse]
  exact h a

theorem loss_nonneg (z : Word) : 0 ≤ loss z := sub_nonneg.mpr (R_le_full z)

theorem loss_distinct_ends {a b : ℕ} (h : a ≠ b) (t : Word) :
    loss (a :: (t ++ [b])) = loss (t ++ [b]) + loss (a :: t) := by
  simp only [loss, List.length_cons, List.length_append, List.length_nil, Nat.zero_add, R_ne h]
  rw [full_step]
  ring

/-- For each fixed core there is a single constant valid for every fresh suffix. -/
theorem loss_polynomial (z : Word) : ∃ L : ℤ, 0 ≤ L ∧ ∀ u, Fresh z u →
    loss (z ++ u) ≤ L * C (u.length+z.length) z.length := by
  induction z with
  | nil =>
    refine ⟨0,le_rfl,?_⟩
    intro u hu
    simp [loss,R_distinct hu.1]
  | cons a z ih =>
    obtain ⟨L,hL,h⟩ := ih
    let K := L + loss (a::z)
    have hk : L ≤ K := le_add_of_nonneg_right (loss_nonneg _)
    have hz : loss (a::z) ≤ K := le_add_of_nonneg_left hL
    refine ⟨K,hL.trans hk,?_⟩
    intro u hu
    obtain ⟨v,rfl⟩ : ∃ v, u = v.reverse := ⟨u.reverse,by simp⟩
    induction v with
    | nil => simpa using hz
    | cons b v ih =>
      rw [List.reverse_cons] at hu ⊢
      have ht : Fresh z (v.reverse ++ [b]) :=
        ⟨hu.1,fun x hx => hu.2 _ (List.mem_cons_of_mem _ hx)⟩
      have hab : a ≠ b := fun he => hu.2 a (by simp) (by simp [he])
      have h₁ := ih hu.dropEnd
      have h₂ := (h _ ht).trans (mul_le_mul_of_nonneg_right hk (C_nonneg _ _))
      rw [List.cons_append, ← List.append_assoc, loss_distinct_ends hab, List.append_assoc,
        ← List.cons_append]
      simp only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add] at h₁ h₂ ⊢
      rw [show v.reverse.length+1+(z.length+1) = v.reverse.length+1+z.length+1 by omega,
        C_pascal, mul_add]
      apply add_le_add h₂
      rwa [show v.reverse.length+1+z.length = v.reverse.length+(z.length+1) by omega]

theorem C_unit (t d : ℕ) : 1 ≤ C (t+d) d := C_pos (by omega)

theorem C_raise (t d : ℕ) : C (t+d+2) d ≤ (d+1 : ℤ) * C (t+d+2) (d+1) := by
  have h := C_next (t+d+2) d
  push_cast at h
  rw [mul_comm, h]
  exact le_mul_of_one_le_right (C_nonneg _ _) (by omega)

/-- Matching exterior symbols may be stripped, keeping the no-third-copy
hypothesis. The order of the core is otherwise completely unrestricted. -/
theorem peel_pair {x : ℕ} {z : Word} (h : PairedAtMost (x :: (z ++ [x]))) :
    PairedAtMost z ∧ x ∉ z := by
  constructor
  · intro a
    have ht := h a
    simp only [List.count_cons, List.count_append] at ht
    omega
  · have ht := h x
    simp only [List.count_cons_self, List.count_append] at ht
    intro hx
    have := List.count_pos_iff.mpr hx
    omega

theorem split_nonpal {z : Word} (h : z.reverse ≠ z) :
    ∃ a b t, z = a :: (t ++ [b]) := by
  cases z with
  | nil => simp at h
  | cons a z =>
    obtain ⟨v,rfl⟩ : ∃ v, z = v.reverse := ⟨z.reverse,by simp⟩
    cases v with
    | nil => simp at h
    | cons b t => exact ⟨a,b,t.reverse,by simp⟩

theorem both_polynomial {z : Word} (hp : PairedAtMost z) (hn : z.reverse ≠ z) :
    ∃ L : ℤ, 0 ≤ L ∧ ∀ u, Fresh z u →
      both z u ≤ L * C (u.length+z.length) z.length := by
  induction hd : z.length using Nat.strong_induction_on generalizing z with
  | ind d ih =>
    obtain ⟨x,b,t,rfl⟩ := split_nonpal hn
    by_cases hxb : x = b
    · subst b
      obtain ⟨ht,hx⟩ := peel_pair hp
      have hnt : t.reverse ≠ t := by
        intro h
        apply hn
        simp [h]
      obtain ⟨L,hL,h⟩ := ih t.length (by simp at hd; omega) ht hnt rfl
      let z := x :: (t ++ [x])
      let D : ℤ := L * (t.length+1 : ℤ)
      let K := R z + D
      have hD : 0 ≤ D := by unfold D; positivity
      have hR := R_positive z
      have hK : D ≤ K := le_add_of_nonneg_left hR.le
      have hbase : R z ≤ K := le_add_of_nonneg_right hD
      have he : z.length = t.length+2 := by simp [z]
      rw [← hd]
      refine ⟨K,hD.trans hK,?_⟩
      intro u hu
      obtain ⟨v,rfl⟩ : ∃ v, u = v.reverse := ⟨u.reverse,by simp⟩
      induction v with
      | nil => simpa [z] using hbase
      | cons a v hi =>
        rw [List.reverse_cons] at hu ⊢
        have hxa : x ≠ a := fun he => hu.2 x (by simp) (by simp [he])
        have hlu := hi hu.dropEnd
        have hsu := h _ (hu.extend hx)
        rw [both_closed hxa]
        change both z v.reverse + _ ≤ K * C ((v.reverse ++ [a]).length+z.length) z.length
        rw [List.length_append, List.length_singleton, he,
          show v.reverse.length+1+(t.length+2) = v.reverse.length+(t.length+2)+1 by omega,
          C_pascal _ (t.length+1), mul_add, add_comm (K * _)]
        apply add_le_add
        · rw [← he]
          exact hlu
        · apply hsu.trans
          have htlen : (x :: (v.reverse ++ [a])).length + t.length =
              v.reverse.length+t.length+2 := by simp; omega
          rw [htlen, show v.reverse.length+(t.length+2) = v.reverse.length+t.length+2 by omega]
          calc
            _ ≤ L * ((t.length+1 : ℤ)* C (v.reverse.length+t.length+2) (t.length+1)) :=
              mul_le_mul_of_nonneg_left (C_raise _ _) hL
            _ = D * C (v.reverse.length+t.length+2) (t.length+1) := (mul_assoc ..).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right hK (C_nonneg _ _)
    · refine ⟨R (x :: (t ++ [b])),(R_positive _).le,?_⟩
      intro u hu
      rw [both_open ⟨x,b,t,rfl,hxb⟩ hu]
      exact le_mul_of_one_le_right (R_positive _).le (C_unit _ _)

end Rinds
