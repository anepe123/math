module

public import PeelingRinds.Estimates

/-!
# Locating a profitable layer

Unrolling the intersection recurrence for eight layers yields the
first eight positive Catalan coefficients. Dropping the nonnegative
boundary terms gives the needed strict margin. This finite calculation
avoids passing to a limit in a changing sum.
-/

@[expose] public section

namespace Rinds

def P (b : ℕ) (z : Word) (r : ℕ) := J b z r (r+1) + J b z (r+1) r
def F (b : ℕ) (z : Word) (r : ℕ) := I b z (r+1) (r+2)

theorem I_nonneg (b : ℕ) (z : Word) (p q : ℕ) : 0 ≤ I b z p q :=
  common_nonneg _ _

theorem J_nonneg (b : ℕ) (z : Word) (p q : ℕ) : 0 ≤ J b z p q := by
  unfold J A I R common
  apply sub_nonneg.mpr
  exact_mod_cast Finset.card_le_card Finset.inter_subset_left

theorem F_pos (b : ℕ) (z : Word) (r : ℕ) : 0 < F b z r := by
  unfold F
  rw [I_step b z (show r ≠ r+1 by omega), I_diag]
  exact add_pos_of_nonneg_of_pos (I_nonneg _ _ _ _) (R_positive _)

theorem I_diag_step (b : ℕ) (z : Word) (r : ℕ) :
    I b z (r+1) (r+1) = I b z r (r+1) + P b z r := by
  rw [I_diag, A_diag, P]
  unfold J
  ring

/-- Only the first eight layers are used. The nonnegative remainders
at i=0 can be discarded. -/
private theorem eight (e : ℕ → ℕ → ℤ) (f : ℕ → ℤ)
    (b : ∀ j, 0 ≤ e 0 j)
    (d : ∀ i, e (i+1) (i+1) = e i (i+1) + f i)
    (s : ∀ i j, i < j → e (i+1) (j+1) = e i (j+1) + e (i+1) j) :
    f 7 + 2*f 6 + 5*f 5 + 14*f 4 + 42*f 3 + 132*f 2 + 429*f 1 + 1430*f 0 ≤ e 8 9 := by
  linarith only [
    b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8, b 9,
    d 0, d 1, d 2, d 3, d 4, d 5, d 6, d 7,
    s 0 1 (by decide), s 0 2 (by decide), s 0 3 (by decide), s 0 4 (by decide), s 0 5 (by decide), s 0 6 (by decide), s 0 7 (by decide), s 0 8 (by decide),
    s 1 2 (by decide), s 1 3 (by decide), s 1 4 (by decide), s 1 5 (by decide), s 1 6 (by decide), s 1 7 (by decide), s 1 8 (by decide),
    s 2 3 (by decide), s 2 4 (by decide), s 2 5 (by decide), s 2 6 (by decide), s 2 7 (by decide), s 2 8 (by decide),
    s 3 4 (by decide), s 3 5 (by decide), s 3 6 (by decide), s 3 7 (by decide), s 3 8 (by decide),
    s 4 5 (by decide), s 4 6 (by decide), s 4 7 (by decide), s 4 8 (by decide),
    s 5 6 (by decide), s 5 7 (by decide), s 5 8 (by decide),
    s 6 7 (by decide), s 6 8 (by decide),
    s 7 8 (by decide)]

theorem eight_bound (b : ℕ) (z : Word) (x : ℕ) :
    P b z (x+7) + 2*P b z (x+6) + 5*P b z (x+5) + 14*P b z (x+4) +
    42*P b z (x+3) + 132*P b z (x+2) + 429*P b z (x+1) + 1430*P b z x ≤
      F b z (x+7) := by
  refine eight (fun i j => I b z (x+i) (x+j)) (fun i => P b z (x+i))
    (fun j => I_nonneg ..) (fun i => I_diag_step b z (x+i)) ?_
  intro i j h
  exact I_step b z (show x+i ≠ x+j by omega)

theorem M_growth (r j : ℕ) : M (r+j) ≤ 4^j * M r := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,pow_succ]
    exact (M_step _).trans ((mul_le_mul_of_nonneg_left ih (by decide : (0:ℤ) ≤ 4)).trans_eq
      (by ring))

theorem scaled_lower {b : ℕ} {z : Word} {x : ℕ}
    (h : ∀ r : ℕ, x ≤ r →
      Tight z.length r (J b z r (r+1)) ∧ Tight z.length r (J b z (r+1) r))
    (i : ℕ) (hi : i ≤ 7) :
    3998 * full z.length * M (x+7) ≤ 1000*4^(7-i)*P b z (x+i) := by
  obtain ⟨⟨hl,_⟩,⟨hr,_⟩⟩ := h (x+i) (by omega)
  have hm := M_growth (x+i) (7-i)
  rw [show x+i+(7-i) = x+7 by omega] at hm
  have hP : 3998*full z.length*M (x+i) ≤ 1000 * P b z (x+i) := by
    unfold P
    linarith only [hl,hr]
  have hs := full_pos z.length
  calc
    _ ≤ 3998 * full z.length * (4^(7-i) * M (x+i)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = 4^(7-i) * (3998*full z.length*M (x+i)) := by ring
    _ ≤ 4^(7-i) * (1000 * P b z (x+i)) := mul_le_mul_of_nonneg_left hP (by positivity)
    _ = _ := by ring

structure Good (b : ℕ) (z : Word) (r : ℕ) (K : ℤ) : Prop where
  positive : 0 < r
  plus : J b z r (r+1) ≤ K
  minus : J b z (r+1) r ≤ K
  margin : 501*K ≤ 100*F b z r

theorem Good.nonneg {b r : ℕ} {z : Word} {K : ℤ} (h : Good b z r K) : 0 ≤ K :=
  (J_nonneg ..).trans h.plus

theorem Good.reverse {b r : ℕ} {z : Word} {K : ℤ} (h : Good b z r K) :
    Good b z.reverse r K :=
  ⟨h.positive, by rw [J_reverse]; exact h.minus, by rw [J_reverse]; exact h.plus,
    by rw [F, I_reverse]; exact h.margin⟩

theorem good_nonpal {b : ℕ} {z : Word} (hz : Below b z) (hp : PairedAtMost z)
    (hn : z.reverse ≠ z) : ∃ r K, Good b z r K := by
  obtain ⟨x,hx⟩ := exclusive_estimates hz hp hn
  let K := max (J b z (x+7) (x+8)) (J b z (x+8) (x+7))
  refine ⟨x+7,K,⟨by omega, le_max_left .., le_max_right .., ?_⟩⟩
  have ht : 1000*K ≤ 2001*full z.length*M (x+7) := by
    obtain ⟨⟨_,hl⟩,⟨_,hr⟩⟩ := hx (x+7) (by omega)
    unfold K
    rw [show x+8 = x+7+1 by omega]
    omega
  have hf := eight_bound b z x
  have h0 := scaled_lower hx 0 (by decide)
  have h1 := scaled_lower hx 1 (by decide)
  have h2 := scaled_lower hx 2 (by decide)
  have h3 := scaled_lower hx 3 (by decide)
  have h4 := scaled_lower hx 4 (by decide)
  have h5 := scaled_lower hx 5 (by decide)
  have h6 := scaled_lower hx 6 (by decide)
  have h7 := scaled_lower hx 7 (by decide)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  have hs := mul_pos (full_pos z.length) (M_pos (x+7))
  linarith only [ht,hf,h0,h1,h2,h3,h4,h5,h6,h7,hs]

theorem palindrome_J (b : ℕ) {z : Word} (h : z.reverse = z) (p q : ℕ) :
    J b z p q = 0 := by
  have he : reads (frame b z q p) = reads (frame b z p q) := by
    rw [← reads_reverse (frame b z q p), frame_reverse,h]
  unfold J A I R common
  rw [he,Finset.inter_self,sub_self]

/-- Each fixed core has a layer with a uniform margin. -/
theorem good_layer {b : ℕ} {z : Word} (hz : Below b z) (hp : PairedAtMost z) :
    ∃ r K, Good b z r K := by
  by_cases hn : z.reverse = z
  · exact ⟨1,0,⟨by decide, (palindrome_J b hn _ _).le, (palindrome_J b hn _ _).le,
      by have := F_pos b z 1; omega⟩⟩
  · exact good_nonpal hz hp hn

end Rinds
