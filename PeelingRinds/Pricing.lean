module

public import PeelingRinds.Profile

/-!
# Certified partial costs

The search visits left endpoints in descending order. The parameter top
is an exclusive bound on left endpoints on either reflected side.
For a right margin j with top ≤ j+1, all strictly nested pairs must
already have been selected on this side. Only these safe intervals are
charged. Omitting other nonnegative costs preserves a lower bound.
-/

@[expose] public section

namespace Rinds

abbrev Table := List (Edge × Profile)

def keys (ts : Table) : List Edge := ts.map Prod.fst

def Accurate (w : Word) (top : ℕ) (ts : Table) : Prop :=
  ∀ t ∈ ts, Hit w t.1 ∧ (top ≤ t.1.2+1 → Sound (inner w t.1) t.1.1 t.2)

def Covered (w : Word) (e : Edge) (ts : Table) : Prop :=
  ∀ f, Hit w f → e.1 < f.1 → e.2 < f.2 → f ∈ keys ts

theorem Accurate.hit {w : Word} {top : ℕ} {ts : Table} (ha : Accurate w top ts)
    {f : Edge} (h : f ∈ keys ts) : Hit w f := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  exact (ha t ht).1

theorem sum_restrict {α : Type} [DecidableEq α] {es xs : List α} (hd : es.Nodup)
    (hx : xs.Nodup) (hs : ∀ x ∈ xs, x ∈ es) (f : α → ℤ)
    (hz : ∀ x ∈ es, x ∉ xs → f x = 0) : (es.map f).sum = (xs.map f).sum := by
  let p := fun x : α => decide (x ∈ xs)
  have hp : (es.filter p).Perm xs := by
    apply (List.perm_ext_iff_of_nodup (hd.filter _) hx).mpr
    intro x
    simp only [List.mem_filter, p, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨hs x h,h⟩⟩
  refine Eq.trans ?_ (hp.map f).sum_eq
  clear hp hd hs
  induction es with
  | nil => simp
  | cons e es ih =>
    have ht := ih (fun x h => hz x (List.mem_cons_of_mem _ h))
    by_cases he : e ∈ xs
    · simp only [List.filter_cons, p, decide_eq_true he, ↓reduceIte, List.map_cons,
        List.sum_cons]
      rw [ht]
    · have := hz e (List.mem_cons_self ..) he
      simpa [p,he,this] using ht

def chargeAt (e : Edge) (t : Edge × Profile) : ℤ :=
  if e.1 < t.1.1 ∧ e.2 < t.1.2 then
    weight (t.1.1-(e.1+1), t.1.2-(e.2+1)) * amount t.2
  else 0

def innerScore (N : ℕ) (e : Edge) (ts : Table) : ℤ :=
  full (width N e) - (ts.map (chargeAt e)).sum

theorem innerScore_eq {n top : ℕ} {w : Word} (hw : Legal n w)
    {ts : Table} (ha : Accurate w top ts) (hd : (keys ts).Nodup)
    {e : Edge} (hs : top ≤ e.2+1) (hc : Covered w e ts) :
    innerScore w.length e ts = R (inner w e) := by
  obtain ⟨es,h,_⟩ := hw.complete
  let f := part w (e.1+1) (e.2+1)
  have hr : (es.map f).sum = ((keys ts).map f).sum := by
    apply sum_restrict h.nodup hd (fun x hx => (h.mem _).mpr (ha.hit hx))
    intro x hx hm
    have hn : ¬(e.1+1 ≤ x.1 ∧ e.2+1 ≤ x.2) :=
      fun he => hm (hc _ ((h.mem _).mp hx) he.1 he.2)
    simp [f, part, ways, hn]
  have he : (keys ts).map f = ts.map (chargeAt e) := by
    rw [keys, List.map_map]
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_apply, f, part, ways, chargeAt, Nat.succ_le_iff]
    split
    · rename_i hn
      rw [Sound.amount_eq hw (ha t ht).1 ((ha t ht).2 (by omega))]
    · rw [zero_mul]
  have hl : loss (inner w e) = (ts.map (chargeAt e)).sum :=
    (loss_cut h (e.1+1) (e.2+1)).trans (hr.trans (congrArg List.sum he))
  rw [loss,inner_length] at hl
  unfold innerScore
  omega

def nested (ts : Table) (e : Edge) : Option Profile :=
  (ts.find? (fun t => t.1 == inside e)).map Prod.snd

def profileAt (N top : ℕ) (e : Edge) (ts : Table) : Profile :=
  if top ≤ e.2+1 then
    buildProfile (width N e) e.1 (innerScore N e ts) (nested ts e)
  else []

theorem profileAt_sound {n top : ℕ} {w : Word} (hw : Legal n w)
    {ts : Table} (ha : Accurate w top ts) (hd : (keys ts).Nodup)
    {e : Edge} (hs : top ≤ e.2+1) (hc : Covered w e ts) :
    Sound (inner w e) e.1 (profileAt w.length top e ts) := by
  rw [profileAt, ite_eq_left hs, innerScore_eq hw ha hd hs hc]
  apply build_sound hw
  · intro hn ht
    obtain ⟨t,hm,he⟩ := List.mem_map.mp (hc _ ht (by simp [inside]) (by simp [inside]))
    have hh : (ts.find? (fun t => t.1 == inside e)).isSome :=
      List.find?_isSome.mpr ⟨t,hm,by simp [he]⟩
    unfold nested at hn
    cases hg : ts.find? (fun t => t.1 == inside e) <;> simp [hg] at hn hh
  · intro v hv
    unfold nested at hv
    cases hf : ts.find? (fun t => t.1 == inside e) with
    | none => simp [hf] at hv
    | some t =>
      have het := List.find?_some hf
      have he : t.1 = inside e := eq_of_beq het
      have ht := ha _ (List.mem_of_find?_eq_some hf)
      simp only [hf, Option.map_some, Option.some.injEq] at hv
      rw [he, hv] at ht
      exact ⟨ht.1, ht.2 (by simp only [inside]; omega)⟩

end Rinds
