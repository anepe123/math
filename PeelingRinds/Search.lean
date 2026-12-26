module

public import PeelingRinds.Pricing

/-!
# A finite search over one side

An edge e with e.1 < e.2 lies closer to the left end. Its second
coordinate is still measured from the right. The same code handles
the other side after reflecting the word. A survivor is a list of
edges (smallest left endpoint first) and a lower bound on their cost.
-/

@[expose] public section

namespace Rinds

structure Test where
  n : ℕ
  top : ℕ
  budget : ℤ
  leftMin : ℤ
  rightMin : ℤ
  deriving Repr

def Test.N (s : Test) := 2*s.n
def Test.k (s : Test) := half s.n
def Test.l (s : Test) := s.n-s.k

def allowed (s : Test) (e : Edge) : Prop :=
  Valid s.N e ∧ singleCost s.N e ≤ s.budget

instance (s : Test) (e : Edge) : Decidable (allowed s e) := by unfold allowed; infer_instance

/-- Check every potentially admissible edge on or above the middle line.
Only the middle line and the region beyond top require a test here. -/
def limits (s : Test) : Bool :=
  (List.range s.n).all fun i =>
    decide (¬ allowed s (i,i)) &&
    (decide (i < s.top) || (List.range' (i+1) (s.N-(2*i+2))).all fun j =>
      decide (¬ allowed s (i,j)))

def endsAt (s : Test) (i : ℕ) : List ℕ :=
  (List.range' (i+1) (s.N-(2*i+2))).filter fun j =>
    decide (singleCost s.N (i,j) ≤ s.budget)

def fits (N : ℕ) (e : Edge) (es : List Edge) : Bool :=
  es.all (fun f => decide (Separate N e f))

abbrev Pick := List Edge × ℤ

def walk (s : Test) (cap : ℤ) : ℕ → ℕ → Table → ℤ → List Pick
  | 0, _, ts, total => [(keys ts,total)]
  | need+1, bound, ts, total =>
    (List.range' need (bound-need)).flatMap fun i =>
      (endsAt s i).flatMap fun j =>
        let e := (i,j)
        if fits s.N e (keys ts) then
          let v := profileAt s.N s.top e ts
          let price := total + weight e * amount v
          if price ≤ cap then walk s cap need i ((e,v)::ts) price else []
        else []

def search (s : Test) (size : ℕ) (cap : ℤ) := walk s cap size s.top [] 0

def Desc (xs : List Edge) : Prop := xs.Pairwise (fun a b => b.1 < a.1)
def leftSide (w : Word) (e : Edge) : Prop := Hit w e ∧ e.1 < e.2

structure Side (w : Word) (xs : List Edge) : Prop where
  desc : Desc xs
  mem : ∀ e, e ∈ xs ↔ leftSide w e

theorem Desc.nodup {xs : List Edge} (h : Desc xs) : xs.Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  exact List.Pairwise.imp (fun {a b} h he => by subst b; omega) h

theorem Desc.length_le {xs : List Edge} {bound : ℕ} (hd : Desc xs)
    (hb : ∀ e ∈ xs, e.1 < bound) : xs.length ≤ bound := by
  induction xs generalizing bound with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hlt, hdesc⟩ := List.pairwise_cons.mp hd
    have h := ih (bound := x.1) hdesc hlt
    have := hb _ (List.mem_cons_self ..)
    rw [List.length_cons]
    omega

structure Contender (s : Test) (w : Word) : Prop where
  legal : Legal s.n w
  loss_le : loss w ≤ s.budget
  checked : limits s = true

theorem Contender.flip {s : Test} {w : Word} (h : Contender s w) :
    Contender s w.reverse := ⟨h.legal.flip, by rw [loss_flip]; exact h.loss_le, h.checked⟩

theorem Contender.len {s : Test} {w : Word} (h : Contender s w) : w.length = s.N :=
  h.legal.length

theorem Contender.allow {s : Test} {w : Word} (h : Contender s w) {e : Edge}
    (he : Hit w e) : allowed s e := by
  have ht := (single_bound he).trans h.loss_le
  unfold allowed
  rw [← h.len]
  exact ⟨he.1,ht⟩

theorem Contender.limit {s : Test} {w : Word} (h : Contender s w) {e : Edge}
    (he : Hit w e) (ho : e.1 ≤ e.2) : e.1 < e.2 ∧ e.1 < s.top := by
  obtain ⟨i,j⟩ := e
  change i ≤ j at ho
  have ha := h.allow he
  have hv := ha.1
  change i+j+2 ≤ s.N at hv
  have hN : s.N = 2*s.n := rfl
  have hc := List.all_eq_true.mp h.checked i (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, List.all_eq_true] at hc
  have hij : i < j := by
    rcases ho.eq_or_lt with rfl | h
    · exact (hc.1 ha).elim
    · exact h
  refine ⟨hij,?_⟩
  rcases hc.2 with ht | hn
  · exact ht
  · exact (hn j (List.mem_range'_1.mpr (by omega)) ha).elim

theorem Contender.end_mem {s : Test} {w : Word} (h : Contender s w) {e : Edge}
    (he : leftSide w e) : e.2 ∈ endsAt s e.1 := by
  obtain ⟨hv,ht⟩ := h.allow he.1
  have := he.2
  unfold Valid at hv
  exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by omega),decide_eq_true ht⟩

theorem Contender.covers {s : Test} {w : Word} (h : Contender s w)
    {e : Edge} {xs : List Edge} {ts : Table}
    (hmem : ∀ f, leftSide w f → f ∈ e :: xs ∨ f ∈ keys ts)
    (hd : Desc (e::xs)) (hs : s.top ≤ e.2+1) : Covered w e ts := by
  intro f hf hi hj
  have hf' : f.1 < f.2 := by
    by_contra hn
    have := (h.flip.limit hf.flip (by simpa using le_of_not_gt hn)).2
    change f.2 < s.top at this
    omega
  rcases hmem f ⟨hf,hf'⟩ with hm | hm
  · rcases List.mem_cons.mp hm with rfl | ht
    · omega
    · have := (List.pairwise_cons.mp hd).1 f ht
      omega
  · exact hm

end Rinds
