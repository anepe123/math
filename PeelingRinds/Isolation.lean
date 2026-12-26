module

public import PeelingRinds.Overlap

/-!
# The one-pair bound

Split all equalities except for the selected pair. Mapping the split
letters back to the original row can only merge readings. In the split
row the only nonzero term of the loss formula is computed exactly.
-/

@[expose] public section

namespace Rinds

/-- The tied letter is the left physical position of the pair.
All other positions use their own index. -/
def mark (N : ℕ) (e : Edge) (k : ℕ) := if k = N-1-e.2 then e.1 else k
def isolatedRow (N : ℕ) (e : Edge) : Word := (List.range N).map (mark N e)

@[simp] theorem isolated_length (N : ℕ) (e : Edge) : (isolatedRow N e).length = N := by
  simp [isolatedRow]

theorem isolated_letter {N k : ℕ} (e : Edge) (h : k < N) :
    letter (isolatedRow N e) k = mark N e k := by
  rw [letter_eq (by simpa using h)]
  simp [isolatedRow]

theorem isolated_complete {N : ℕ} {e : Edge} (h : Valid N e) :
    Complete (isolatedRow N e) [e] := by
  refine ⟨by simp, ?_⟩
  intro f
  unfold Hit Valid
  unfold Valid at h
  rw [isolated_length, List.mem_singleton]
  constructor
  · rintro rfl
    refine ⟨h, ?_⟩
    rw [isolated_letter _ (by omega), isolated_letter _ (by omega)]
    unfold mark
    split_ifs <;> omega
  · rintro ⟨hv, heq⟩
    rw [isolated_letter _ (by omega), isolated_letter _ (by omega)] at heq
    unfold mark at heq
    split_ifs at heq <;> exact Prod.ext (by omega) (by omega)

theorem restored {w : Word} {e : Edge} (he : Hit w e) :
    (isolatedRow w.length e).map (letter w) = w := by
  unfold isolatedRow
  rw [List.map_map]
  refine Eq.trans ?_ (letters_range w)
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, mark]
  split
  · rename_i h
    rw [h,he.2]
  · rfl

/-- The argument m is the number of letters *strictly between* the endpoints. -/
def singleOverlap (m : ℕ) : ℤ := if m ≤ 1 then full (m+1) else full m
def singleCost (N : ℕ) (e : Edge) := weight e * singleOverlap (width N e)

theorem single_exact {w : Word} {e : Edge} (h : Complete w [e]) :
    overlap w e = singleOverlap (width w.length e) := by
  have he := (h.mem _).mp (List.mem_singleton.mpr rfl)
  have hv := he.1
  unfold Valid at hv
  have nh : ¬ Hit w (inside e) := by
    intro ht
    have := List.mem_singleton.mp ((h.mem _).mpr ht)
    have hne := congrArg Prod.fst this
    simp [inside] at hne
  have hf : letter w e.1 ∉ inner w e := by
    intro hm
    obtain ⟨k,hk,heq⟩ := List.mem_iff_getElem.mp hm
    rw [← letter_eq hk] at heq
    unfold inner at hk heq
    rw [cut_length] at hk
    rw [cut_letter hk] at heq
    let f : Edge := (e.1,w.length-1-(e.1+1+k))
    have ht : Hit w f := by
      refine ⟨?_, ?_⟩
      · simp only [Valid,f]
        omega
      · simp only [f]
        rw [show w.length-1-(w.length-1-(e.1+1+k)) = e.1+1+k by omega, heq]
    have hf := congrArg Prod.snd (List.mem_singleton.mp ((h.mem _).mpr ht))
    simp only [f] at hf
    omega
  have hz : R (inner w e) = full (width w.length e) := by
    have hl : loss (inner w e) = 0 := by
      rw [inner, loss_cut h]
      simp [part, ways]
    rw [loss, inner_length, sub_eq_zero] at hl
    exact hl.symm
  rw [he.overlap_eq, singleOverlap]
  split
  · rename_i hs
    rw [both_short (by simpa using hs) (fresh_one hf), inner_length]
    rfl
  · rw [both_open (inner_open (by omega) nh) (fresh_one hf), hz]

theorem single_bound {w : Word} {e : Edge} (he : Hit w e) :
    singleCost w.length e ≤ loss w := by
  have h := isolated_complete he.1
  have hs : loss (isolatedRow w.length e) = singleCost w.length e := by
    rw [loss_formula h, List.map_singleton, List.sum_singleton, cost,
      single_exact h, isolated_length]
    rfl
  have hr := R_map_le (letter w) (isolatedRow w.length e)
  rw [restored he] at hr
  rw [← hs, loss, loss, isolated_length]
  exact sub_le_sub_left hr _

end Rinds
