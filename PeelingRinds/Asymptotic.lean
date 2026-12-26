module

public import PeelingRinds.FixedCore
public import Mathlib.Data.List.Permutation
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Asymptotically balanced blocks

The quantitative inequality in `fixed_core` implies the limit
formulation. We also prove uniformity over all double-occurrence
cores with a bounded number of symbols.
-/

@[expose] public section

namespace Rinds
open Filter Topology

def Works (b : ℕ) (z : Word) (a T : ℕ) : Prop :=
  ∀ t ≥ T, ∀ w : Word, List.Disjoint (frame b z t t) w →
    1000*w.length ≤ 1001*(frame b z t t).length → Improves a (frame b z t t ++ w)

theorem Works.later {b a T U : ℕ} {z : Word} (h : Works b z a T) (hTU : T ≤ U) :
    Works b z a U :=
  fun _ ht => h _ (hTU.trans ht)

private theorem uniform_list (b : ℕ) (zs : List Word) :
    ∃ T : ℕ, ∀ z ∈ zs, Legal b z → ∃ a > b, Works b z a T := by
  induction zs with
  | nil => exact ⟨0,by simp⟩
  | cons z zs ih =>
    obtain ⟨T,hT⟩ := ih
    by_cases hz : Legal b z
    · obtain ⟨a,U,ha,hu⟩ := fixed_core hz.below hz.pairedAtMost
      refine ⟨max T U, ?_⟩
      intro x hx h
      rcases List.mem_cons.mp hx with rfl | hm
      · exact ⟨a,ha,Works.later hu (le_max_right ..)⟩
      · obtain ⟨d,hd,hv⟩ := hT x hm h
        exact ⟨d,hd,hv.later (le_max_left ..)⟩
    · refine ⟨T, ?_⟩
      intro x hx h
      rcases List.mem_cons.mp hx with rfl | hm
      · contradiction
      · exact hT _ hm h

/-- A single threshold suffices for all cores of bounded size.
The location of the transposition may depend on the core. -/
theorem bounded_cores (bound : ℕ) :
    ∃ T : ℕ, ∀ b ≤ bound, ∀ z, Legal b z → ∃ a > b, Works b z a T := by
  have h (b : ℕ) : ∃ T : ℕ, ∀ z, Legal b z → ∃ a > b, Works b z a T := by
    obtain ⟨T,hT⟩ := uniform_list b (List.range b ++ List.range b).permutations
    exact ⟨T,fun z hz => hT z (List.mem_permutations.mpr hz) hz⟩
  induction bound with
  | zero =>
    obtain ⟨T,hT⟩ := h 0
    refine ⟨T,?_⟩
    intro b hb
    have : b = 0 := by omega
    subst b
    exact hT
  | succ n ih =>
    obtain ⟨T,hT⟩ := ih
    obtain ⟨U,hU⟩ := h (n+1)
    refine ⟨max T U,?_⟩
    intro b hb z hz
    rcases hb.eq_or_lt with rfl | hlt
    · obtain ⟨a,ha,hw⟩ := hU z hz
      exact ⟨a,ha,hw.later (le_max_right ..)⟩
    · obtain ⟨a,ha,hw⟩ := hT b (by omega) z hz
      exact ⟨a,ha,hw.later (le_max_left ..)⟩

private theorem ratio_eventually {l r : ℕ → ℕ} (hl : ∀ᶠ i in atTop, 0 < l i)
    (h : Tendsto (fun i => (r i : ℝ) / (l i : ℝ)) atTop (𝓝 1)) :
    ∀ᶠ i in atTop, 1000*r i ≤ 1001*l i := by
  have ht := h.eventually (gt_mem_nhds (show (1 : ℝ) < 1001/1000 by norm_num))
  refine (hl.and ht).mono ?_
  rintro i ⟨hi,hq⟩
  have hh := (div_lt_div_iff₀ (show 0 < (l i : ℝ) by exact_mod_cast hi)
    (show (0:ℝ) < 1000 by norm_num)).mp hq
  rw [mul_comm (r i : ℝ)] at hh
  exact_mod_cast hh.le

/-- A fixed core and two growing blocks whose length ratio tends to one.
The symbol a and its neighbour a+1 can be chosen once and for all. -/
theorem asymptotic_swap {b : ℕ} {z : Word} (hz : Legal b z)
    (t : ℕ → ℕ) (w : ℕ → Word)
    (ht : Tendsto t atTop atTop)
    (hw : ∀ i, List.Disjoint (frame b z (t i) (t i)) (w i))
    (hr : Tendsto (fun i => ((w i).length : ℝ) /
      ((frame b z (t i) (t i)).length : ℝ)) atTop (𝓝 1)) :
    ∃ a > b, ∀ᶠ i in atTop, Improves a (frame b z (t i) (t i) ++ w i) := by
  obtain ⟨a,T,ha,h⟩ := fixed_core hz.below hz.pairedAtMost
  have hpos : ∀ᶠ i in atTop, 0 < (frame b z (t i) (t i)).length :=
    (ht.eventually_gt_atTop 0).mono (fun i hi => by rw [frame_length]; omega)
  have hm := ratio_eventually hpos hr
  exact ⟨a,ha,((tendsto_atTop.mp ht T).and hm).mono
    (fun i hi => h _ hi.1 _ (hw i) hi.2)⟩

/-- Even a varying core chosen from a bounded number of pairs eventually
admits a strict improvement. -/
theorem bounded_asymptotic_swap (bound : ℕ) (b t : ℕ → ℕ) (z w : ℕ → Word)
    (hb : ∀ i, b i ≤ bound) (hz : ∀ i, Legal (b i) (z i))
    (ht : Tendsto t atTop atTop)
    (hw : ∀ i, List.Disjoint (frame (b i) (z i) (t i) (t i)) (w i))
    (hr : Tendsto (fun i => ((w i).length : ℝ) /
      ((frame (b i) (z i) (t i) (t i)).length : ℝ)) atTop (𝓝 1)) :
    ∀ᶠ i in atTop, ∃ a > b i, Improves a (frame (b i) (z i) (t i) (t i) ++ w i) := by
  obtain ⟨T,hT⟩ := bounded_cores bound
  have hpos : ∀ᶠ i in atTop, 0 < (frame (b i) (z i) (t i) (t i)).length :=
    (ht.eventually_gt_atTop 0).mono (fun i hi => by rw [frame_length]; omega)
  have hm := ratio_eventually hpos hr
  refine ((tendsto_atTop.mp ht T).and hm).mono ?_
  rintro i ⟨hi,hq⟩
  obtain ⟨a,ha,hu⟩ := hT _ (hb i) _ (hz i)
  exact ⟨a,ha,hu _ hi _ (hw i) hq⟩

end Rinds
