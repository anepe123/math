module

public import PeelingRinds.Loss

/-!
# A legal word is a perfect matching

Every label has a unique edge. Edge sets will provide a representation
of a word independent of the spelling of the alphabet.
-/

@[expose] public section

namespace Rinds

theorem Legal.flip {n : ℕ} {w : Word} (hw : Legal n w) : Legal n w.reverse :=
  (List.reverse_perm _).trans hw

def touches (N : ℕ) (e : Edge) (x : ℕ) : Prop := x = e.1 ∨ x = N-1-e.2

def Separate (N : ℕ) (e f : Edge) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ N-1-f.2 ∧ N-1-e.2 ≠ f.1 ∧ e.2 ≠ f.2

instance (N : ℕ) (e f : Edge) : Decidable (Separate N e f) := by unfold Separate; infer_instance

theorem Legal.locate {n : ℕ} {w : Word} (hw : Legal n w) {x : ℕ} (hx : x < n) :
    ∃ e : Edge, Hit w e ∧ letter w e.1 = x ∧
      ∀ t < w.length, letter w t = x ↔ touches w.length e t := by
  let a := (List.range w.length).filter (fun i => letter w i == x)
  have ha : a.length = 2 := by
    have ht := congrArg (List.count x) (letters_range w)
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter, hw.count x,
      ite_eq_left hx] at ht
    exact ht
  obtain ⟨i,j,hij⟩ := List.length_eq_two.mp ha
  have hb : a.Pairwise (fun u v => u < v) := List.pairwise_lt_range.filter _
  rw [hij] at hb
  have hlt : i < j := (List.pairwise_cons.mp hb).1 j (by simp)
  have hm (t : ℕ) : t = i ∨ t = j ↔ t < w.length ∧ letter w t = x := by
    have h : t ∈ a ↔ t < w.length ∧ letter w t = x := by simp [a]
    simpa [hij] using h
  have hi := (hm i).mp (.inl rfl)
  have hj := (hm j).mp (.inr rfl)
  have he : w.length-1-(w.length-1-j) = j := by omega
  refine ⟨(i,w.length-1-j), ⟨?_,?_⟩, hi.2, ?_⟩
  · simp only [Valid]
    omega
  · simp only [he, hi.2, hj.2]
  · intro t ht
    simp only [touches, he, hm t, ht, true_and]

theorem Legal.match_iff {n : ℕ} {w : Word} (hw : Legal n w) {e : Edge}
    (he : Hit w e) {x : ℕ} (hx : x < w.length) :
    letter w x = letter w e.1 ↔ touches w.length e x := by
  obtain ⟨hv,heq⟩ := he
  unfold Valid at hv
  have hl : e.1 < w.length := by omega
  have hr : w.length-1-e.2 < w.length := by omega
  obtain ⟨f, hf, _, hocc⟩ := hw.locate (hw.mem.mp (letter_mem hl))
  have h₁ := (hocc _ hl).mp rfl
  have h₂ := (hocc _ hr).mp heq.symm
  have ht := hf.1
  unfold Valid at ht
  unfold touches at h₁ h₂
  have : e = f := Prod.ext (by omega) (by omega)
  exact (hocc _ hx).trans (by rw [this])

theorem Legal.unique_edge {n : ℕ} {w : Word} (hw : Legal n w) {e f : Edge}
    (he : Hit w e) (hf : Hit w f) (h : letter w e.1 = letter w f.1) : e = f := by
  have hv := he.1
  have ht := hf.1
  unfold Valid at hv ht
  have h₁ := (hw.match_iff hf (by omega : e.1 < w.length)).mp h
  have h₂ := (hw.match_iff hf (by omega : w.length-1-e.2 < w.length)).mp (he.2.symm.trans h)
  unfold touches at h₁ h₂
  exact Prod.ext (by omega) (by omega)

theorem Legal.separate {n : ℕ} {w : Word} (hw : Legal n w) {e f : Edge}
    (he : Hit w e) (hf : Hit w f) (h : e ≠ f) : Separate w.length e f := by
  have hx := mt (hw.unique_edge he hf) h
  refine ⟨fun h => hx (by rw [h]), fun h => hx (by rw [h, ← hf.2]),
    fun h => hx (by rw [he.2, h]), fun h => hx (by rw [he.2,hf.2,h])⟩

theorem Legal.complete {n : ℕ} {w : Word} (hw : Legal n w) :
    ∃ es, Complete w es ∧ es.length = n := by
  have h : ∀ x : ℕ, ∃ e : Edge, x < n → Hit w e ∧ letter w e.1 = x := by
    intro x
    by_cases hx : x < n
    · obtain ⟨e,he,hl,_⟩ := hw.locate hx
      exact ⟨e,fun _ => ⟨he,hl⟩⟩
    · exact ⟨(0,0),fun h => (hx h).elim⟩
  choose f hf using h
  refine ⟨(List.range n).map f, ⟨List.nodup_range.map_on ?_, ?_⟩, by simp⟩
  · intro a ha b hb he
    rw [← (hf a (List.mem_range.mp ha)).2, ← (hf b (List.mem_range.mp hb)).2, he]
  · intro e
    rw [List.mem_map]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact (hf i (List.mem_range.mp hi)).1
    · intro he
      have hv := he.1
      unfold Valid at hv
      have hx : letter w e.1 < n := hw.mem.mp (letter_mem (by omega))
      exact ⟨_,List.mem_range.mpr hx,hw.unique_edge (hf _ hx).1 he (hf _ hx).2⟩

theorem Legal.inner_fresh {n : ℕ} {w : Word} (hw : Legal n w) {e : Edge}
    (he : Hit w e) : letter w e.1 ∉ cut w (e.1+1) (e.2+1) := by
  intro hm
  obtain ⟨t,ht,heq⟩ := List.mem_iff_getElem.mp hm
  rw [← letter_eq ht] at heq
  rw [cut_length] at ht
  rw [cut_letter ht] at heq
  have hx := (hw.match_iff he (by omega : e.1+1+t < w.length)).mp heq
  unfold touches at hx
  omega

end Rinds
