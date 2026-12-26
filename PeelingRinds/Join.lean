module

public import PeelingRinds.Grid

/-!
# Adding the losses of independent blocks

`join x y` places a relabelled reflected copy of y on the right.
The score is the sum of the two scores obtained by supplying fresh
suffixes, less the duplicated all-distinct score.
-/

@[expose] public section

namespace Rinds

def join (k : ℕ) (x y : Word) : Word := x ++ (y.map (k + ·)).reverse

theorem Legal.below {k : ℕ} {x : Word} (hx : Legal k x) : Below k x :=
  fun _ ha => hx.mem.mp ha

theorem join_legal {k l : ℕ} {x y : Word} (hx : Legal k x) (hy : Legal l y) :
    Legal (k+l) (join k x y) := by
  have hr := (List.reverse_perm _).trans (List.Perm.map (k + ·) hy)
  apply (List.Perm.append hx hr).trans
  rw [List.map_append, List.range_add, List.perm_iff_count]
  intro x
  simp only [List.count_append]
  omega

theorem fresh_change {b c : ℕ} {x : Word} (hb : Below b x) (hc : Below c x) (q : ℕ) :
    R (x ++ List.range' b q) = R (x ++ List.range' c q) := by
  rw [extend_correct hb q (x.length+q) le_rfl, extend_correct hc q (x.length+q) le_rfl]

theorem fresh_reverse {l : ℕ} {y : Word} (hy : Legal l y) (k m : ℕ) :
    R ((List.range' (k+2*l) m).reverse ++ (y.map (k + ·)).reverse) =
      R (y ++ List.range' l m) := by
  have h : Below (2*l) y := by
    intro x hx
    have := hy.mem.mp hx
    omega
  have he : List.range' (k+2*l) m = (List.range' (2*l) m).map (k + ·) := by
    simp [List.range'_eq_map_range, List.map_map, Function.comp_def, Nat.add_assoc]
  rw [he, ← List.reverse_append, R_reverse, ← List.map_append,
    R_map _ (fun _ _ h => Nat.add_left_cancel h), fresh_change h hy.below]

theorem join_count {k l : ℕ} {x y : Word} (hx : Legal k x) (hy : Legal l y) :
    R (join k x y) = R (x ++ List.range' k (2*l)) +
      R (y ++ List.range' l (2*k)) - full (2*k+2*l) := by
  let P : ℕ → Prop := fun a => a < k ∨ k+2*l ≤ a
  let u := (List.range' (k+2*l) (2*k)).reverse
  let v := (y.map (k + ·)).reverse
  let t := List.range' k (2*l)
  have h₁ : OnSide P x := fun _ ha => Or.inl (hx.mem.mp ha)
  have h₂ : OnSide P u := fun _ ha =>
    Or.inr (List.mem_range'_1.mp (List.mem_reverse.mp ha)).1
  have h₃ : OnSide (fun a => ¬ P a) v := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    have := hy.mem.mp hb
    unfold P
    omega
  have h₄ : OnSide (fun a => ¬ P a) t := by
    intro a ha
    have := List.mem_range'_1.mp ha
    unfold P
    omega
  have hd : (u ++ t).Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_reverse.mpr (List.nodup_range' 1)), List.nodup_range' 1, ?_⟩
    exact fun a ha b hb he => h₄ _ hb (he ▸ h₂ _ ha)
  have hf : R (u ++ t) = full (2*k+2*l) := by
    rw [R_distinct hd]
    simp [u,t]
  have hi := right_independent P x u v t h₁ h₂ h₃ h₄
    (by simp [u,hx.length]) (by simp [v,t,hy.length])
  have hr : R (u ++ v) = R (y ++ List.range' l (2*k)) := fresh_reverse hy k _
  change R (x ++ v) = R (x ++ t) + R (y ++ List.range' l (2*k)) - full (2*k+2*l)
  omega

/-- Extending a framed row by fresh labels just increments q. -/
theorem frame_append (b : ℕ) (z : Word) (p q : ℕ) :
    frame b z p p ++ List.range' (b+p) q = frame b z p (p+q) := by
  have h := frame_frame b p z 0 q
  rw [Nat.add_zero] at h
  rw [← h]
  simp [frame]

theorem block_score {k : ℕ} (hk : 3 ≤ k) (q : ℕ) :
    R (block k ++ List.range' k q) = (coreGrid (k-3) (k-3+q)).1 := by
  rw [← core_A (by omega)]
  have h := frame_append 3 core (k-3) q
  rw [show 3+(k-3) = k by omega] at h
  exact congrArg R h

theorem reference_count {n : ℕ} (hn : 8 ≤ n) :
    R (reference n) =
      (coreGrid (half n-3) (half n-3+2*(n-half n))).1 +
      (coreGrid (n-half n-3) (n-half n-3+2*half n)).1 -
      full (2*half n+2*(n-half n)) := by
  have hk : 3 ≤ half n := by unfold half; omega
  have hl : 3 ≤ n-half n := by unfold half; omega
  exact (join_count (legal_block hk) (legal_block hl)).trans
    (by rw [block_score hk, block_score hl])

end Rinds
