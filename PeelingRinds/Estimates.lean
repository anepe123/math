module

public import PeelingRinds.Polynomial
public import PeelingRinds.Swap

/-!
# The exclusive count one step above the diagonal

We provide integer inequalities, with explicit relative tolerance, for
both directions. No symmetry assumption is made on the core.
-/

@[expose] public section

namespace Rinds

theorem full_pos (d : ℕ) : 0 < full d := by unfold full; positivity

theorem full_add {d : ℕ} (hd : 0 < d) (q : ℕ) : full (d+q) = full d * 2^q := by
  rw [full, full, show d+q-1 = d-1+q by omega, pow_add]

theorem J_axis_identity (b : ℕ) {z : Word} (hd : 0 < z.length) (q : ℕ) :
    J b z 0 q - full z.length * H 0 q =
      full z.length - loss (z ++ List.range' b q) - both z (List.range' b q) := by
  have hi : I b z 0 q = both z (List.range' b q) := by simp [I,frame,both]
  have ha : A b z 0 q = R (z ++ List.range' b q) := by simp [A,frame]
  rw [J,ha,hi,H_axis,loss,List.length_append, List.length_range', full_add hd]
  ring

theorem J_axis_bound {b : ℕ} {z : Word} (hz : Below b z)
    (hp : PairedAtMost z) (hn : z.reverse ≠ z) :
    ∃ A : ℤ, 0 ≤ A ∧ ∀ q, 0 < q →
      |J b z 0 q - full z.length * H 0 q| ≤ A * B z.length 0 q := by
  obtain ⟨L,hL,hl⟩ := loss_polynomial z
  obtain ⟨P,hP,hp'⟩ := both_polynomial hp hn
  have hd : 0 < z.length := by
    obtain ⟨x,y,t,rfl⟩ := split_nonpal hn
    simp
  have hs := full_pos z.length
  refine ⟨full z.length + 2*(L+P), by positivity, ?_⟩
  intro q hq
  have hf : Fresh z (List.range' b q) := by
    refine ⟨List.nodup_range' 1,?_⟩
    intro x hx hm
    exact (hz _ hx).not_ge (List.mem_range'_1.mp hm).1
  have h₁ := hl _ hf
  have h₂ := hp' _ hf
  rw [List.length_range'] at h₁ h₂
  have hb := B_axis_pos hd hq
  have h₃ := mul_le_mul_of_nonneg_left hb hs.le
  have h₄ := mul_le_mul_of_nonneg_left
    (show C (q+z.length) z.length ≤ 2 * B z.length 0 q by
      have := B_axis z.length q
      omega) (add_nonneg hL hP)
  have h₅ := mul_nonneg (add_nonneg hL hP)
    (show 0 ≤ B z.length 0 q by omega)
  have h₆ : 0 ≤ both z (List.range' b q) := common_nonneg _ _
  have h₇ := loss_nonneg (z ++ List.range' b q)
  rw [J_axis_identity b hd, abs_le]
  constructor <;> linarith only [hs,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

/-- Two-sided estimate with a relative error of at most 1/2000. -/
def Tight (d r : ℕ) (x : ℤ) : Prop :=
  1999*full d*M r ≤ 1000*x ∧ 1000*x ≤ 2001*full d*M r

theorem exclusive_estimate {b : ℕ} {z : Word} (hz : Below b z)
    (hp : PairedAtMost z) (hn : z.reverse ≠ z) :
    ∃ r₀, ∀ r : ℕ, r₀ ≤ r → Tight z.length r (J b z r (r+1)) := by
  obtain ⟨a,ha,haxis⟩ := J_axis_bound hz hp hn
  let e : ℤ := full z.length + a*z.length*2^(1+z.length)
  refine ⟨(1000*e).toNat, ?_⟩
  intro r hr
  have he := triangle_bound (J b z) _ _ _ (J_diag b z) (fun _ _ h => J_step b z h.ne)
    haxis r (r+1) (by omega)
  exact near_sandwich (full_pos _) (near_error (full_pos _).le ha he)
    (show 1000*e ≤ (r+1 : ℤ) by omega)

theorem exclusive_estimates {b : ℕ} {z : Word} (hz : Below b z)
    (hp : PairedAtMost z) (hn : z.reverse ≠ z) :
    ∃ r₀, ∀ r : ℕ, r₀ ≤ r →
      Tight z.length r (J b z r (r+1)) ∧ Tight z.length r (J b z (r+1) r) := by
  obtain ⟨N,hN⟩ := exclusive_estimate hz hp hn
  obtain ⟨M,hM⟩ := exclusive_estimate hz.reverse hp.reverse (by simpa using hn.symm)
  refine ⟨max N M, fun r hr => ⟨hN r (by omega),?_⟩⟩
  simpa only [J_reverse,List.length_reverse] using hM r (by omega)

end Rinds
