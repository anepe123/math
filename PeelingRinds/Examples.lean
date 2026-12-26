module

public import PeelingRinds.Join
public import PeelingRinds.Swap

/-!
# Exact certificates for the finite counterexamples

Here r is the number of untouched layers around [1,2,0,0,1,2].
The adjacent exchange is between labels r+3 and r+4. Thus r=3
is the first-page example (7 with 6), while r=4 is the uniform
construction used for the infinite family (8 with 7).
-/

@[expose] public section

namespace Rinds

theorem Reflects.swap {b : ℕ} {z : Word} (hz : Reflects b z) (h : Below b z) (r : ℕ) :
    Reflects (b+r+2) (swapCore b z r) := by
  obtain ⟨f,hi,hf,he⟩ := hz
  refine ⟨exchange (b+r) (b+r+1) ∘ f, (exchange_injective _ _).comp hi, ?_, ?_⟩
  · intro i hi
    simp only [Function.comp_apply, hf i (by omega)]
    unfold exchange
    split_ifs <;> omega
  · have ht : (List.range' b r).map f = List.range' b r :=
      (List.map_congr_left (g := id) (fun x hx => hf _ (List.mem_range'_1.mp hx).1)).trans
        (List.map_id _)
    have hu : (Rinds.frame b z r r).map f = Rinds.frame b z.reverse r r := by
      simp only [Rinds.frame, List.map_append, List.map_reverse, ht, he]
    rw [← List.map_map]
    simp only [swapCore, List.reverse_cons, List.reverse_append, List.reverse_nil,
      List.nil_append, List.singleton_append, List.map_cons, List.map_append, List.map_nil, hu,
      hf (b+r) (by omega), hf (b+r+1) (by omega),
      exchange_left, exchange_right, frame_reverse, (h.reverse.frame r).fixed]
    simp

theorem swap_perm (b : ℕ) (z : Word) (r : ℕ) :
    (swapCore b z r).Perm (frame b z (r+2) (r+2)) := by
  simp only [swapCore, frame_left, frame_right]
  simp only [List.append_assoc, List.singleton_append, Nat.add_assoc]
  exact List.Perm.swap _ _ _

def swapped (r k : ℕ) : Word :=
  frame (3+r+2) (swapCore 3 core r) (k-(3+r+2)) (k-(3+r+2))

theorem legal_swapped {r k : ℕ} (hk : 3+r+2 ≤ k) : Legal k (swapped r k) := by
  have h : Legal (3+r+2) (swapCore 3 core r) := by
    have hx : Legal 3 core := by unfold Legal; decide
    rw [Nat.add_assoc]
    exact (swap_perm _ _ _).trans (hx.frame (r+2))
  simpa only [swapped, show 3+r+2+(k-(3+r+2)) = k by omega] using h.frame (k-(3+r+2))

def swapEdge (r q : ℕ) : ℤ :=
  let k := (coreGrid r (r+1)).1 - (coreGrid r (r+1)).2
  (coreGrid (r+2) (r+2+q)).1 + (coreGrid (r+1) (r+2)).2 - k - k - (q : ℤ)*k

theorem swap_edge {r : ℕ} (hr : 0 < r) (q : ℕ) :
    A (3+r+2) (swapCore 3 core r) 0 q = swapEdge r q := by
  have h := swap_axis core_below hr q
  rw [core_reflects.jsymm (r+1) r] at h
  unfold J at h
  rw [core_A (by omega), core_A (by omega), core_I (by omega), core_I (by omega)] at h
  unfold swapEdge
  linarith only [h]

def swapGrid (r p q : ℕ) := grid (swapEdge r) (swapEdge r 0) (p+q) p q

theorem swap_grid {r p q : ℕ} (hr : 0 < r) (h : p ≤ q) :
    (A (3+r+2) (swapCore 3 core r) p q, I (3+r+2) (swapCore 3 core r) p q) =
      swapGrid r p q := by
  have h₀ : R (swapCore 3 core r) = swapEdge r 0 := by
    simpa only [A, frame_zero] using swap_edge hr 0
  exact grid_correct (core_reflects.swap core_below r) _ _ (swap_edge hr)
    (fun _ => (I_axis (core_below.swap r) (swap_open ..) _).trans h₀) (p+q) p q le_rfl h

theorem swapped_score {r k : ℕ} (hr : 0 < r) (hk : 3+r+2 ≤ k) (q : ℕ) :
    R (swapped r k ++ List.range' k q) =
      (swapGrid r (k-(3+r+2)) (k-(3+r+2)+q)).1 := by
  let p := k-(3+r+2)
  have h := frame_append (3+r+2) (swapCore 3 core r) p q
  rw [show 3+r+2+p = k by unfold p; omega] at h
  exact (congrArg R h).trans (congrArg Prod.fst (swap_grid hr (by omega)))

def variant (r n : ℕ) : Word := swapped r (half n) ++ rightBlock n

theorem variant_count {r n : ℕ} (hr : 0 < r) (hk : 3+r+2 ≤ half n)
    (hl : 3 ≤ n-half n) :
    R (variant r n) =
      (swapGrid r (half n-(3+r+2)) (half n-(3+r+2)+2*(n-half n))).1 +
      (coreGrid (n-half n-3) (n-half n-3+2*half n)).1 -
      full (2*half n+2*(n-half n)) := by
  exact (join_count (legal_swapped hk) (legal_block hl)).trans
    (by rw [swapped_score hr hk, block_score hl])

theorem variant_four (n : ℕ) : variant 4 n = challenger n := by
  have he : swapCore 3 core 4 = new := by decide
  unfold variant swapped challenger shifted
  rw [he]

/-- The 66-card witness exchanges the 10th and 11th entries, using 1-based positions. -/
def witness33 : Word := variant 3 33

theorem witness33_swap :
    witness33 = (reference 33).take 9 ++ [6,7] ++ (reference 33).drop 11 ∧
    reference 33 = (reference 33).take 9 ++ [7,6] ++ (reference 33).drop 11 := by
  decide +kernel

theorem legal_witness33 : Legal 33 witness33 :=
  legal_join (by decide) (legal_swapped (by decide : 3+3+2 ≤ half 33))

theorem reference33_count : R (reference 33) = 36892222255475650257 := by
  rw [reference_count (by decide)]
  decide +kernel

theorem witness33_count : R witness33 = 36892222395598457277 := by
  rw [witness33, variant_count (by decide) (by decide) (by decide)]
  decide +kernel

theorem gain33 : R witness33 - R (reference 33) = 140122807020 := by
  rw [reference33_count, witness33_count]
  decide +kernel

/-- A counterexample to the universal assertion, independent of the asymptotic analysis. -/
theorem counterexample33 : ¬ Optimal 33 (reference 33) := by
  intro h
  have := h.2 _ legal_witness33
  have := gain33
  omega

theorem not_conjecture : ¬ Conjecture :=
  fun h => counterexample33 (h 33 (by decide))

theorem uniform_gain33 : R (challenger 33) - R (reference 33) = 83068837740 := by
  rw [← variant_four, variant_count (by decide) (by decide) (by decide), reference33_count]
  decide +kernel

theorem reference36_count : R (reference 36) = 2361152746212584366248 := by
  rw [reference_count (by decide)]
  decide +kernel

theorem challenger36_count : R (challenger 36) = 2361152746281084147136 := by
  rw [← variant_four, variant_count (by decide) (by decide) (by decide)]
  decide +kernel

theorem gain36 : R (challenger 36) - R (reference 36) = 68499780888 := by
  rw [reference36_count, challenger36_count]
  decide +kernel

end Rinds
