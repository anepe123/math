module

public import PeelingRinds.Completeness

/-!
# Separating and recombining the two orientations

All competitors, even rows in which the two sets of pairs interleave,
are accounted for. The separation check is on physical positions.
-/

@[expose] public section

namespace Rinds

theorem side_exists {n : ℕ} {w : Word} (hw : Legal n w) : ∃ xs, Side w xs := by
  obtain ⟨es,h,_⟩ := hw.complete
  let test := fun e : Edge => decide (e.1 < e.2)
  let cmp := fun e f : Edge => decide (f.1 ≤ e.1)
  let xs := (es.filter test).mergeSort cmp
  have hn : xs.Nodup := (h.nodup.filter test).mergeSort
  have hm (e : Edge) : e ∈ xs ↔ leftSide w e := by
    simp [xs, test, leftSide, h.mem]
  refine ⟨xs, ?_, hm⟩
  have hsort : xs.Pairwise (fun e f => cmp e f = true) := by
    apply List.pairwise_mergeSort
    · simp only [cmp, decide_eq_true_iff]
      intros
      omega
    · intro a b
      simp [cmp]
      omega
  have hne := List.nodup_iff_pairwise_ne.mp hn
  apply (hsort.and hne).imp_of_mem
  intro a b ha hb ht
  have hd := (hw.separate ((hm _).mp ha).1 ((hm _).mp hb).1 ht.2).1
  have hle : b.1 ≤ a.1 := of_decide_eq_true ht.1
  omega

theorem sides_complete {s : Test} {w : Word} (h : Contender s w)
    {xs ys : List Edge} (hx : Side w xs) (hy : Side w.reverse ys) :
    Complete w (xs ++ ys.map Prod.swap) := by
  have hright (e : Edge) :
      e ∈ ys.map Prod.swap ↔ Hit w e ∧ e.2 < e.1 := by
    rw [List.mem_map]
    constructor
    · rintro ⟨f,hf,rfl⟩
      obtain ⟨hh,hl⟩ := (hy.mem f).mp hf
      exact ⟨by simpa using hh.flip, hl⟩
    · rintro ⟨hh,hl⟩
      exact ⟨e.swap, (hy.mem _).mpr ⟨hh.flip,hl⟩,by simp⟩
  constructor
  · refine List.nodup_append.mpr ⟨hx.desc.nodup, hy.desc.nodup.map ?_, ?_⟩
    · intro a b h
      simpa using congrArg Prod.swap h
    · intro e he f hf heq
      subst f
      exact (hright e |>.mp hf).2.not_ge ((hx.mem e).mp he).2.le
  · intro e
    rw [List.mem_append, hx.mem, hright]
    constructor
    · exact fun h => h.elim (·.1) (·.1)
    · intro he
      rcases lt_or_ge e.2 e.1 with h'|h'
      · exact Or.inr ⟨he,h'⟩
      · exact Or.inl ⟨he,(h.limit he h').1⟩

theorem sides_length {s : Test} {w : Word} (h : Contender s w)
    {xs ys : List Edge} (hx : Side w xs) (hy : Side w.reverse ys) :
    xs.length + ys.length = s.n := by
  obtain ⟨es,hc,he⟩ := h.legal.complete
  have hf := sides_complete h hx hy
  have hp := (List.perm_ext_iff_of_nodup hf.nodup hc.nodup).mpr
    (fun e => (hf.mem e).trans (hc.mem e).symm)
  simpa using hp.length_eq.trans he

theorem sides_loss {s : Test} {w : Word} (h : Contender s w)
    {xs ys : List Edge} (hx : Side w xs) (hy : Side w.reverse ys) :
    (xs.map (cost w)).sum + (ys.map (cost w.reverse)).sum = loss w := by
  have hf (e : Edge) : cost w e.swap = cost w.reverse e := by
    simpa using cost_flip w.reverse e
  rw [loss_formula (sides_complete h hx hy), List.map_append, List.sum_append, List.map_map]
  simp only [Function.comp_def, hf]

def compatible (N : ℕ) (xs ys : List Edge) : Bool :=
  xs.all fun e => ys.all fun f => decide (Separate N e f.swap)

theorem sides_compatible {s : Test} {w : Word} (h : Contender s w)
    {xs ys : List Edge} (hx : Side w xs) (hy : Side w.reverse ys) :
    compatible s.N xs.reverse ys.reverse = true := by
  simp only [compatible, List.all_eq_true, List.mem_reverse, decide_eq_true_iff]
  intro e he f hf
  obtain ⟨ha,ha'⟩ := (hx.mem e).mp he
  obtain ⟨hb,hb'⟩ := (hy.mem f).mp hf
  rw [← h.len]
  apply h.legal.separate ha (by simpa using hb.flip)
  intro heq
  rw [heq] at ha'
  exact hb'.not_ge ha'.le

/-- Equal physical pairings ignore the spelling of the labels. -/
def SamePairs (u v : Word) : Prop :=
  u.length = v.length ∧ ∀ e, Hit u e ↔ Hit v e

theorem SamePairs.symm {u v : Word} (h : SamePairs u v) : SamePairs v u :=
  ⟨h.1.symm, fun e => (h.2 e).symm⟩

theorem SamePairs.of_subset {n : ℕ} {u v : Word} (hu : Legal n u)
    (hv : Legal n v) (h : ∀ e, Hit u e → Hit v e) : SamePairs u v := by
  obtain ⟨xs,hx,hxl⟩ := hu.complete
  obtain ⟨ys,hy,hyl⟩ := hv.complete
  have hs : xs ⊆ ys := fun {e} he => (hy.mem _).mpr (h e ((hx.mem _).mp he))
  have hp := (List.subperm_of_subset hx.nodup hs).perm_of_length_le (by omega)
  exact ⟨hu.length.trans hv.length.symm,
    fun e => (hx.mem e).symm.trans (hp.mem_iff.trans (hy.mem e))⟩

theorem SamePairs.relabel {n : ℕ} {u v : Word} (h : SamePairs u v) (hu : Legal n u) :
    ∃ f : ℕ → ℕ, u.map f = v := by
  have hx : ∀ x : ℕ, ∃ y : ℕ, ∀ i < u.length, letter u i = x → letter v i = y := by
    intro x
    by_cases ht : x < n
    · obtain ⟨e,he,_,heq⟩ := hu.locate ht
      refine ⟨letter v e.1,?_⟩
      intro i hi hl
      rcases (heq _ hi).mp hl with rfl | h'
      · rfl
      · rw [h', h.1]
        exact ((h.2 e).mp he).2.symm
    · exact ⟨0, fun i hi hl => (ht (hl ▸ hu.mem.mp (letter_mem hi))).elim⟩
  choose f hf using hx
  refine ⟨f,?_⟩
  calc
    _ = ((List.range u.length).map (letter u)).map f := by rw [letters_range]
    _ = (List.range u.length).map (letter v) := by
      rw [List.map_map]
      exact List.map_congr_left (fun i hi => (hf _ i (List.mem_range.mp hi) rfl).symm)
    _ = v := by rw [h.1, letters_range]

theorem SamePairs.count {n : ℕ} {u v : Word} (h : SamePairs u v) (hu : Legal n u)
    (hv : Legal n v) : R u = R v := by
  obtain ⟨f,hf⟩ := h.relabel hu
  obtain ⟨g,hg⟩ := h.symm.relabel hv
  exact le_antisymm (hg ▸ R_map_le g v) (hf ▸ R_map_le f u)

/-- Uniqueness modulo renaming the symbols and reversing the full word. -/
def UniqueBest (n : ℕ) (v : Word) : Prop :=
  Optimal n v ∧ ∀ u, Legal n u → R v ≤ R u → SamePairs u v ∨ SamePairs u.reverse v

end Rinds
