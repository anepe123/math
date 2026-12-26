module

public import PeelingRinds.Comparison
public import PeelingRinds.Join

/-!
# Fixed cores cannot remain optimal

We prove a quantitative strengthening. The right block can be *any*
disjoint word of length at most 1001/1000 times the left length, even
the empty word. The depth of the beneficial transposition is fixed once
the core is fixed. Thus asymptotically equal lengths are covered.
-/

@[expose] public section

namespace Rinds

/-- Exactly one adjacent transposition. The definition also records
the two labels, so that the same swap can be used for every outer size. -/
def Adjacent (a : ℕ) (u v : Word) : Prop :=
  ∃ l t : Word, u = l ++ (a+1) :: a :: t ∧ v = l ++ a :: (a+1) :: t

theorem Adjacent.perm {a : ℕ} {u v : Word} (h : Adjacent a u v) : v.Perm u := by
  obtain ⟨l,t,rfl,rfl⟩ := h
  exact List.Perm.append_left _ (List.Perm.swap ..)

theorem Adjacent.surround {a : ℕ} {u v : Word} (h : Adjacent a u v) (x y : Word) :
    Adjacent a (x ++ u ++ y) (x ++ v ++ y) := by
  obtain ⟨l,t,rfl,rfl⟩ := h
  exact ⟨x ++ l,t ++ y,by simp,by simp⟩

theorem Adjacent.framed {a : ℕ} {u v : Word} (h : Adjacent a u v) (d p : ℕ) (w : Word) :
    Adjacent a (frame d u p p ++ w) (frame d v p p ++ w) := by
  simpa only [frame,List.append_assoc] using
    h.surround (List.range' d p).reverse (List.range' d p ++ w)

theorem adjacent_core (b : ℕ) (z : Word) (r : ℕ) :
    Adjacent (b+r) (frame b z (r+2) (r+2)) (swapCore b z r) := by
  refine ⟨[], frame b z r r ++ [b+r,b+r+1], ?_, rfl⟩
  simp only [frame_left, frame_right]
  simp [Nat.add_assoc]

def replacement (b : ℕ) (z : Word) (r p : ℕ) : Word :=
  frame (b+r+2) (swapCore b z r) p p

theorem old_as_frame (b : ℕ) (z : Word) (r p : ℕ) :
    frame b z (r+2+p) (r+2+p) = frame (b+r+2) (frame b z (r+2) (r+2)) p p := by
  rw [Nat.add_assoc b r 2, frame_frame]

theorem replacement_adjacent (b : ℕ) (z : Word) (r p : ℕ) (w : Word) :
    Adjacent (b+r) (frame b z (r+2+p) (r+2+p) ++ w) (replacement b z r p ++ w) := by
  rw [old_as_frame]
  exact (adjacent_core b z r).framed _ _ _

theorem replacement_gain {b : ℕ} {z : Word} (hz : Below b z) (r p : ℕ)
    {w : Word} (hw : List.Disjoint (frame b z (r+2+p) (r+2+p)) w) :
    R (replacement b z r p ++ w) - R (frame b z (r+2+p) (r+2+p) ++ w) =
      gainA b z r p (p+w.length) := by
  let u := frame b z (r+2+p) (r+2+p)
  let v := replacement b z r p
  let fresh := List.range' (b+r+2+p) w.length
  let P := fun x => x ∈ u
  have hv : v.Perm u := by
    simpa using (replacement_adjacent b z r p []).perm
  have hu' : OnSide P u := fun _ hx => hx
  have hv' : OnSide P v := fun _ hx => hv.mem_iff.mp hx
  have hw' : OnSide (fun a => ¬P a) w := fun _ hx hm => hw hm hx
  have hf : OnSide (fun a => ¬P a) fresh := by
    intro x hx hm
    have h₁ := (List.mem_range'_1.mp hx).1
    have h₂ := hz.frame (r+2+p) x hm
    omega
  refine (right_independent P v u w fresh hv' hu' hw' hf hv.length_eq (by simp [fresh])).trans ?_
  unfold u v fresh replacement gainA A
  rw [old_as_frame, frame_append, frame_append]

def Improves (a : ℕ) (u : Word) := ∃ v, Adjacent a u v ∧ R u < R v

theorem profitable_layer {b r : ℕ} {z : Word} {K : ℤ} (hz : Below b z)
    (hg : Good b z r K) (p : ℕ) {w : Word}
    (hw : List.Disjoint (frame b z (r+2+p) (r+2+p)) w)
    (hm : 100*(p+w.length+2) ≤ 301*(p+1)) :
    Improves (b+r) (frame b z (r+2+p) (r+2+p) ++ w) := by
  refine ⟨_, replacement_adjacent b z r p w, ?_⟩
  rw [← sub_pos, replacement_gain hz r p hw]
  exact gain_positive hz hg (by omega) hm

@[simp] theorem frame_length (b : ℕ) (z : Word) (p q : ℕ) :
    (frame b z p q).length = p + z.length + q := by simp [frame,Nat.add_assoc]

/-- For a fixed core the *same* transposition works, independent of
the number of layers and the order of the disjoint right block. -/
theorem fixed_core {b : ℕ} {z : Word} (hz : Below b z) (hp : PairedAtMost z) :
    ∃ a t₀ : ℕ, b < a ∧ ∀ t ≥ t₀, ∀ w : Word,
      List.Disjoint (frame b z t t) w →
      1000*w.length ≤ 1001*(frame b z t t).length →
      Improves a (frame b z t t ++ w) := by
  obtain ⟨r,K,hg⟩ := good_layer hz hp
  refine ⟨b+r, 1000*(z.length+r+2), by have := hg.positive; omega, ?_⟩
  intro t ht w hw hm
  have he : t = r+2+(t-(r+2)) := by omega
  rw [he] at hw ⊢
  apply profitable_layer hz hg _ hw
  rw [frame_length] at hm
  omega

/-- The change preserves the multiplicities of an arbitrary full row. -/
theorem Improves.legal {n a : ℕ} {u : Word} (h : Improves a u) (hu : Legal n u) :
    ∃ v, Legal n v ∧ Adjacent a u v ∧ R u < R v := by
  obtain ⟨v,hv,hr⟩ := h
  exact ⟨v,hv.perm.trans hu,hv,hr⟩

theorem Improves.not_optimal {n a : ℕ} {u : Word} (h : Improves a u) :
    ¬ Optimal n u := by
  intro hu
  obtain ⟨v,hv,_,hr⟩ := h.legal hu.1
  exact hr.not_ge (hu.2 v hv)

/-- The two-block formulation with both blocks double-occurrence words.
The second block may be in any order. -/
theorem fixed_core_legal {b : ℕ} {z : Word} (hz : Legal b z) :
    ∃ a t₀ : ℕ, b < a ∧ ∀ t ≥ t₀, ∀ l : ℕ, ∀ y : Word, Legal l y →
      1000*l ≤ 1001*(b+t) →
      let u := join (b+t) (frame b z t t) y
      Legal (b+t+l) u ∧ ∃ v, Legal (b+t+l) v ∧ Adjacent a u v ∧ R u < R v := by
  obtain ⟨a,t₀,ha,h⟩ := fixed_core hz.below hz.pairedAtMost
  refine ⟨a,t₀,ha,?_⟩
  intro t ht l y hy hl
  have hleg := join_legal (hz.frame t) hy
  refine ⟨hleg,?_⟩
  have hdis : List.Disjoint (frame b z t t) (y.map (b+t + ·)).reverse := by
    intro x hx hm
    have h₁ := (hz.frame t).mem.mp hx
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
    omega
  exact (h t ht _ hdis (by
    rw [List.length_reverse, List.length_map, hy.length, (hz.frame t).length]
    omega)).legal hleg

end Rinds
