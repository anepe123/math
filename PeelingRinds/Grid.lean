module

public import PeelingRinds.Mirror

/-!
# Evaluation by the two recurrences

The first table adds fresh symbols to a short word. The second computes
the two profiles on a triangle. Only the suffixes of the six-letter core
ever require evaluating the original finite sets. Both evaluators recurse
structurally on fuel, with separate proofs that the fuel suffices.
-/

@[expose] public section

namespace Rinds

/-- The best possible score of a row of a given length (unrestricted alphabet). -/
def full (n : ℕ) : ℤ := 2 ^ (n-1)

theorem full_step (n : ℕ) : full (n+2) = full (n+1) + full (n+1) := by
  simp only [full, Nat.add_sub_cancel]
  rw [show n+2-1 = n+1 by omega, pow_succ]
  ring

theorem R_le_full (w : Word) : R w ≤ full w.length := by
  induction w using ends_induction with
  | hn => simp [full]
  | hs => simp [full]
  | step a b w l r =>
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at *
    rw [R_ends, full_step]
    have := common_nonneg (w ++ [b]) (a :: w)
    split <;> omega

theorem R_distinct {w : Word} (h : w.Nodup) : R w = full w.length := by
  induction w using ends_induction with
  | hn => simp [full]
  | hs => simp [full]
  | step a b w l r =>
    have ht := (List.nodup_cons.mp h).2
    have hs : (a :: w).Nodup := h.sublist (List.sublist_append_left (a :: w) [b])
    have hab : a ≠ b := by
      intro he
      exact (List.nodup_cons.mp h).1 (by simp [he])
    rw [R_ne hab, l hs, r ht]
    simp only [List.length_append, List.length_cons, List.length_nil, full_step]

theorem extend_step {b a : ℕ} (h : a < b) (w : Word) (q : ℕ) :
    R ((a :: w) ++ List.range' b (q+1)) =
      R (w ++ List.range' b (q+1)) + R ((a :: w) ++ List.range' b q) := by
  rw [List.range'_1_concat, List.cons_append, ← List.append_assoc, R_ne (by omega)]
  rw [List.append_assoc, List.cons_append]

def extend : ℕ → Word → ℕ → ℤ
  | _, [], q => full q
  | _, a :: w, 0 => R (a :: w)
  | 0, _ :: _, _+1 => 0
  | d+1, a :: w, q+1 => extend d w (q+1) + extend d (a :: w) q

theorem extend_correct {b : ℕ} {w : Word} (hw : Below b w)
    (q d : ℕ) (hd : w.length + q ≤ d) :
    R (w ++ List.range' b q) = extend d w q := by
  induction d generalizing w q with
  | zero =>
    obtain ⟨rfl,rfl⟩ : w = [] ∧ q = 0 := by simp at hd; exact hd
    simp [extend, full]
  | succ d ih =>
    cases w with
    | nil =>
      rw [List.nil_append, R_distinct (List.nodup_range' 1), List.length_range', extend]
    | cons a w =>
      cases q with
      | zero => simp [extend]
      | succ q =>
        have hl := hw a (by simp)
        have hr : Below b w := fun x hx => hw x (List.mem_cons_of_mem _ hx)
        rw [extend_step hl, extend, ih hr _ (by simp at hd; omega), ih hw _ (by omega)]

/-- A table entry records (all, common). The arguments `e` and `i` supply
the boundary row and boundary intersection, respectively. -/
def grid (e : ℕ → ℤ) (i : ℤ) : ℕ → ℕ → ℕ → ℤ × ℤ
  | _, 0, q => (e q, i)
  | 0, _+1, _ => (0,0)
  | _+1, _+1, 0 => (0,0)
  | d+1, p+1, q+1 =>
    let l := grid e i d p (q+1)
    if p = q then
      let a := l.1 + (l.1 - l.2)
      (a,a)
    else
      let r := grid e i d (p+1) q
      (l.1+r.1, l.2+r.2)

theorem grid_correct {b : ℕ} {z : Word} (hz : Reflects b z)
    (e : ℕ → ℤ) (i : ℤ) (he : ∀ q, A b z 0 q = e q) (hi : ∀ q, I b z 0 q = i)
    (d p q : ℕ) (hd : p+q ≤ d) (hp : p ≤ q) :
    (A b z p q, I b z p q) = grid e i d p q := by
  induction d generalizing p q with
  | zero =>
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    rw [grid, he, hi]
  | succ d ih =>
    cases p with
    | zero => rw [grid, he, hi]
    | succ p =>
      cases q with
      | zero => omega
      | succ q =>
        rw [grid, ← ih p (q+1) (by omega) (by omega)]
        dsimp only
        split
        · rename_i h
          subst q
          rw [I_diag, A_diag, hz.jsymm]
          rfl
        · rename_i h
          rw [A_step b z h, I_step b z h, ← ih (p+1) q (by omega) (by omega)]

theorem core_reflects : Reflects 3 core := by
  let f (x : ℕ) := if x = 1 then 2 else if x = 2 then 1 else x
  refine ⟨f, ?_, ?_, by decide⟩
  · intro a b h
    unfold f at h
    split_ifs at h <;> omega
  · intro i hi
    unfold f
    split_ifs <;> omega

theorem core_below : Below 3 core := by simp [Below, core]

theorem core_open : OpenCore core := ⟨1,2,[2,0,0,1],rfl,by decide⟩
theorem core_count : R core = 20 := by decide +kernel

def coreEdge (q : ℕ) : ℤ := extend (6+q) core q

theorem core_axis (q : ℕ) : A 3 core 0 q = coreEdge q := by
  simpa [A, frame, coreEdge] using extend_correct core_below q (6+q) (by simp [core])

def coreGrid (p q : ℕ) := grid coreEdge 20 (p+q) p q

theorem core_grid {p q : ℕ} (h : p ≤ q) :
    (A 3 core p q, I 3 core p q) = coreGrid p q :=
  grid_correct core_reflects _ _ core_axis
    (fun _ => (I_axis core_below core_open _).trans core_count) (p+q) p q le_rfl h

theorem core_A {p q : ℕ} (h : p ≤ q) : A 3 core p q = (coreGrid p q).1 :=
  congrArg Prod.fst (core_grid h)
theorem core_I {p q : ℕ} (h : p ≤ q) : I 3 core p q = (coreGrid p q).2 :=
  congrArg Prod.snd (core_grid h)

end Rinds
