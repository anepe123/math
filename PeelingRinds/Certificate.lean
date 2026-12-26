module

public import PeelingRinds.Sides

/-!
# A checker for the finite classification

Each record supplies three numerical guesses: total loss and a lower
bound for each side. We verify the loss from the candidate's actual
score, exclude imbalanced splits, check both lower bounds, and then
require that every compatible survivor has the candidate's pairing.
No assumption about optimality or the quality of the guesses is used.
-/

@[expose] public section

namespace Rinds

def noLargerSide (s : Test) : Bool :=
  (List.range' (s.k+1) (s.top-s.k)).all fun m => (search s m s.budget).isEmpty

def leftPicks (s : Test) := search s s.k (s.budget-s.rightMin)
def rightPicks (s : Test) := search s s.l (s.budget-s.leftMin)

def agrees (v : Word) (xs ys : List Edge) : Bool :=
  (xs.all (fun e => decide (Hit v e))) &&
  (ys.all (fun e => decide (Hit v e.swap)))

def checkJoin (s : Test) (v : Word) (x y : Pick) : Bool :=
  if x.2 + y.2 ≤ s.budget ∧ compatible s.N x.1 y.1 = true then agrees v x.1 y.1
  else true

def verify (s : Test) (v : Word) : Bool :=
  limits s && noLargerSide s && decide (s.leftMin + s.rightMin ≤ s.budget) &&
    (leftPicks s).all (fun x => decide (s.leftMin ≤ x.2)) &&
    (rightPicks s).all (fun y => decide (s.rightMin ≤ y.2)) &&
    (leftPicks s).all (fun x => (rightPicks s).all (checkJoin s v x))

structure Checked (s : Test) (v : Word) : Prop where
  limit : limits s = true
  size : noLargerSide s = true
  budget : s.leftMin + s.rightMin ≤ s.budget
  left : ∀ x ∈ leftPicks s, s.leftMin ≤ x.2
  right : ∀ y ∈ rightPicks s, s.rightMin ≤ y.2
  join : ∀ x ∈ leftPicks s, ∀ y ∈ rightPicks s, checkJoin s v x y = true

theorem checked_of_verify {s : Test} {v : Word} (h : verify s v = true) : Checked s v := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

theorem side_limit {s : Test} {w : Word} (h : Contender s w)
    {xs : List Edge} (hx : Side w xs) (hm : noLargerSide s = true)
    (hc : (xs.map (cost w)).sum ≤ s.budget) : xs.length ≤ s.k := by
  have ht : xs.length ≤ s.top := by
    apply hx.desc.length_le
    intro e he
    obtain ⟨hh,hl⟩ := (hx.mem _).mp he
    exact (h.limit hh hl.le).2
  by_contra hn
  have he := List.all_eq_true.mp hm xs.length (List.mem_range'_1.mpr (by omega))
  obtain ⟨b,_,hb⟩ := search_complete h hx hc
  rw [List.isEmpty_iff.mp he] at hb
  contradiction

theorem lower_bound {s : Test} {w : Word} (h : Contender s w)
    {xs : List Edge} (hx : Side w xs) (cap low : ℤ) (hc : low ≤ cap)
    (hs : ∀ x ∈ search s xs.length cap, low ≤ x.2) :
    low ≤ (xs.map (cost w)).sum := by
  by_cases hp : (xs.map (cost w)).sum ≤ cap
  · obtain ⟨b,hb,hmem⟩ := search_complete h hx hp
    exact (hs _ hmem).trans hb
  · omega

/-- Orient the longer side to the left. A larger true cost on one side
is allowed if it is compensated by the other. -/
theorem Checked.oriented {s : Test} {v w : Word} (hv : Legal s.n v)
    (c : Checked s v) (h : Contender s w)
    {xs ys : List Edge} (hx : Side w xs) (hy : Side w.reverse ys)
    (hn : ys.length ≤ xs.length) : SamePairs w v := by
  have ht := sides_loss h hx hy
  have hb := h.loss_le
  have hs := sides_length h hx hy
  have hx0 := sum_cost_nonneg w xs
  have hy0 := sum_cost_nonneg w.reverse ys
  have hxk := side_limit h hx c.size (by omega)
  have hk : xs.length = s.k := by unfold Test.k half at *; omega
  have hl : ys.length = s.l := by unfold Test.l; omega
  have hc := c.budget
  have hxl := lower_bound h hx (s.budget-s.rightMin) s.leftMin (by omega)
    (by rw [hk]; exact c.left)
  have hyl := lower_bound h.flip hy (s.budget-s.leftMin) s.rightMin (by omega)
    (by rw [hl]; exact c.right)
  obtain ⟨a,ha,ham⟩ := search_complete h hx (cap := s.budget-s.rightMin) (by omega)
  obtain ⟨b,hb',hbm⟩ := search_complete h.flip hy (cap := s.budget-s.leftMin) (by omega)
  rw [hk] at ham
  rw [hl] at hbm
  have he := c.join (xs.reverse,a) ham (ys.reverse,b) hbm
  have hcompat := sides_compatible h hx hy
  have hp : a+b ≤ s.budget := by omega
  simp only [checkJoin, hp, hcompat, and_self, ↓reduceIte, agrees,
    Bool.and_eq_true, List.all_eq_true, List.mem_reverse, decide_eq_true_iff] at he
  apply SamePairs.of_subset h.legal hv
  intro e hh
  have hem := ((sides_complete h hx hy).mem e).mpr hh
  rcases List.mem_append.mp hem with hx' | hy'
  · exact he.1 e hx'
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hy'
    exact he.2 f hf

theorem Checked.exhaustive {s : Test} {v w : Word} (hv : Legal s.n v)
    (c : Checked s v) (h : Contender s w) : SamePairs w v ∨ SamePairs w.reverse v := by
  obtain ⟨xs,hx⟩ := side_exists h.legal
  obtain ⟨ys,hy⟩ := side_exists h.legal.flip
  rcases le_total ys.length xs.length with hl | hr
  · exact .inl (c.oriented hv h hx hy hl)
  · exact .inr (c.oriented hv h.flip hy (by simpa using hx : Side w.reverse.reverse xs) hr)

theorem certify (s : Test) (v : Word) (hv : Legal s.n v)
    (hp : R v = full s.N - s.budget) (hc : verify s v = true) : UniqueBest s.n v := by
  have c := checked_of_verify hc
  have all (w : Word) (hw : Legal s.n w) (h : R v ≤ R w) :
      SamePairs w v ∨ SamePairs w.reverse v := by
    have hl : loss w ≤ s.budget := by
      rw [loss, show w.length = s.N from hw.length]
      omega
    exact c.exhaustive hv ⟨hw,hl,c.limit⟩
  refine ⟨⟨hv,?_⟩,all⟩
  intro w hw
  rcases le_total (R w) (R v) with h | h
  · exact h
  · rcases all w hw h with he | he
    · exact (he.count hw hv).le
    · exact ((R_reverse w).symm.trans (he.count hw.flip hv)).le

end Rinds
