module

public import PeelingRinds.Search

/-! # Completeness of branch-and-bound on a single side -/

@[expose] public section

namespace Rinds

theorem Contender.new_price {s : Test} {w : Word} (h : Contender s w)
    {e : Edge} (he : Hit w e) {ts : Table} (ha : Accurate w s.top ts)
    (hd : (keys ts).Nodup) (hc : s.top ≤ e.2+1 → Covered w e ts) :
    let v := profileAt s.N s.top e ts
    Accurate w s.top ((e,v)::ts) ∧ weight e * amount v ≤ cost w e := by
  dsimp only
  have hv (hs : s.top ≤ e.2+1) : Sound (inner w e) e.1 (profileAt s.N s.top e ts) := by
    rw [← h.len]
    exact profileAt_sound h.legal ha hd hs (hc hs)
  constructor
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | hh
    · exact ⟨he,hv⟩
    · exact ha _ hh
  · by_cases hs : s.top ≤ e.2+1
    · rw [Sound.amount_eq h.legal he (hv hs)]
      exact le_rfl
    · rw [profileAt, ite_eq_right hs]
      simpa [amount] using cost_nonneg w e

/-- Every actual suffix whose true cost fits the budget reaches a leaf.
The leaf's reported cost can only be lower. -/
theorem walk_complete {s : Test} {w : Word} (h : Contender s w) (xs : List Edge)
    (bound : ℕ) (ts : Table) (p cap : ℤ)
    (hd : Desc xs) (hb : ∀ e ∈ xs, e.1 < bound)
    (hs : ∀ e ∈ xs, leftSide w e)
    (hm : ∀ e, leftSide w e → e ∈ xs ∨ e ∈ keys ts)
    (ha : Accurate w s.top ts) (hn : (xs ++ keys ts).Nodup)
    (hle : p + (xs.map (cost w)).sum ≤ cap) :
    ∃ b, b ≤ p + (xs.map (cost w)).sum ∧
      (xs.reverse ++ keys ts,b) ∈ walk s cap xs.length bound ts p := by
  induction xs generalizing bound ts p with
  | nil => exact ⟨p, by simp, by simp [walk]⟩
  | cons e xs ih =>
    have hx := hs e (List.mem_cons_self ..)
    obtain ⟨hi,hdesc⟩ := List.pairwise_cons.mp hd
    have hmax := hb e (List.mem_cons_self ..)
    have hmin := Desc.length_le hdesc hi
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hn
    have hkd := (List.nodup_append.mp hnd).2.1
    have hfit : fits s.N e (keys ts) = true := by
      apply List.all_eq_true.mpr
      intro f hf
      apply decide_eq_true
      rw [← h.len]
      exact h.legal.separate hx.1 (ha.hit hf) (fun he =>
        hne (List.mem_append_right _ (he.symm ▸ hf)))
    let v := profileAt s.N s.top e ts
    let ts' := (e,v)::ts
    let b' := p + weight e * amount v
    obtain ⟨ha',hc⟩ := h.new_price hx.1 ha hkd (h.covers hm hd)
    change weight e * amount v ≤ cost w e at hc
    have hkeys : keys ts' = e :: keys ts := rfl
    have hn' : (xs ++ keys ts').Nodup := by
      rw [hkeys]
      exact List.perm_middle.nodup_iff.mpr hn
    have hm' : ∀ f, leftSide w f → f ∈ xs ∨ f ∈ keys ts' := by
      intro f hf
      rw [hkeys, List.mem_cons]
      have := hm _ hf
      rw [List.mem_cons] at this
      tauto
    rw [List.map_cons, List.sum_cons] at hle
    have hmny : b' + (xs.map (cost w)).sum ≤ cap := by unfold b'; omega
    have hprice : b' ≤ cap := by have := sum_cost_nonneg w xs; omega
    obtain ⟨b,hle',hmem⟩ := ih e.1 ts' b' hdesc hi
      (fun f hf => hs _ (List.mem_cons_of_mem _ hf)) hm' ha' hn' hmny
    refine ⟨b,?_,?_⟩
    · rw [List.map_cons, List.sum_cons]
      unfold b' at hle'
      omega
    · rw [List.length_cons, walk]
      refine List.mem_flatMap.mpr ⟨e.1,List.mem_range'_1.mpr (by omega),?_⟩
      refine List.mem_flatMap.mpr ⟨e.2,h.end_mem hx,?_⟩
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      dsimp only
      rw [ite_eq_left hfit, ite_eq_left hprice]
      exact hmem

theorem search_complete {s : Test} {w : Word} (h : Contender s w)
    {xs : List Edge} (hx : Side w xs) {cap : ℤ} (hle : (xs.map (cost w)).sum ≤ cap) :
    ∃ b, b ≤ (xs.map (cost w)).sum ∧ (xs.reverse,b) ∈ search s xs.length cap := by
  have hl (e : Edge) (he : e ∈ xs) := (hx.mem e).mp he
  have hb (e : Edge) (he : e ∈ xs) := (h.limit (hl e he).1 (hl e he).2.le).2
  simpa [search, keys] using walk_complete h xs s.top [] 0 cap hx.desc hb hl
    (fun e he => Or.inl ((hx.mem e).mpr he)) (by simp [Accurate])
    (by simpa [keys] using hx.desc.nodup) (by simpa using hle)

end Rinds
