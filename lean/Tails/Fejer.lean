import Tails.Weight

open Finset
open scoped ComplexConjugate

namespace Tails

variable {L J s : ℕ}

lemma weightExpand (L J : ℕ) (t : ℤ) :
    (weight L J t : ℂ) = 2 / (modes L J : ℂ) ^ 2 *
       ∑ a ∈ range (modes L J), ∑ b ∈ range (modes L J), phase L ((a : ℤ)-b) t := by
  rw [weight, Complex.sq_norm, Complex.ofReal_mul, ← Complex.mul_conj]
  push_cast
  unfold partialWave
  rw [map_sum, sum_mul]
  simp_rw [mul_sum, phase_diff]

lemma freqBound (hj : 0 < J) (hL : 32 * J ≤ L)
    (hs : s ≤ J) {a b : ℕ} (ha : a ∈ range (modes L J)) (hb : b ∈ range (modes L J)) :
    |((a : ℤ) - b) * s| < L := by
  have h := (modeBounds hj hL).2.1
  have h1 : modes L J * J < L := by
    rw [show modes L J * (8*J) = 8*(modes L J * J) by ring] at h
    omega
  have h2 : |(a : ℤ) - b| ≤ (modes L J : ℤ) := by
    rw [mem_range] at ha hb
    rw [abs_le]
    omega
  rw [abs_mul, Nat.abs_cast]
  exact lt_of_le_of_lt (mul_le_mul h2 (show (s : ℤ) ≤ J by exact_mod_cast hs)
    (by positivity) (by positivity)) (by exact_mod_cast h1)

lemma diagonal (hj : 0 < J) (hL : 32 * J ≤ L) (hs : 0 < s)
    (hl : s ≤ J) (hd : s ∣ L) {f : ℕ → ℂ} (hf : Function.Periodic f s)
    {a : ℕ} (ha : a ∈ range (modes L J)) :
    ∑ t ∈ range L, ∑ b ∈ range (modes L J), phase L ((a : ℤ)-b) t * f t =
      ∑ t ∈ range L, f t := by
  rw [sum_comm, sum_eq_single_of_mem a ha]
  · simp [phase_zero]
  intro b hb hne
  exact modeCancels hs hd hf (by omega) (freqBound hj hL hl ha hb)

/-- Exact reproduction up to the common factor 2/m, for every permitted period. -/
theorem reproduce (hj : 0 < J) (hL : 32 * J ≤ L) (hs : 0 < s)
    (hl : s ≤ J) (hd : s ∣ L) {f : ℕ → ℂ} (hf : Function.Periodic f s) :
    ∑ t ∈ range L, (weight L J t : ℂ) * f t =
      2 / (modes L J : ℂ) * ∑ t ∈ range L, f t := by
  have h4 := (modeBounds hj hL).1
  have hn : (modes L J : ℂ) ≠ 0 := by exact_mod_cast (show modes L J ≠ 0 by omega)
  simp_rw [weightExpand, mul_assoc (2 / (modes L J : ℂ) ^ 2), sum_mul]
  rw [← mul_sum, sum_comm]
  have step (a : ℕ) (ha : a ∈ range (modes L J)) := diagonal hj hL hs hl hd hf ha
  rw [sum_congr rfl step, sum_const, card_range, nsmul_eq_mul]
  field_simp

theorem reproduceMean (hj : 0 < J) (hL : 32 * J ≤ L) (hs : 0 < s)
    (hl : s ≤ J) (hd : s ∣ L) {f : ℕ → ℝ} (hf : Function.Periodic f s) :
    ∑ t ∈ range L, weight L J t * f t =
      (2 * L / (modes L J : ℝ)) * mean L f := by
  have hh : 0 < L := by omega
  have h : Function.Periodic (fun i => (f i : ℂ)) s := fun i => congrArg Complex.ofReal (hf i)
  have e := reproduce hj hL hs hl hd h
  have hl0 : (L : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  apply Complex.ofReal_inj.mp
  unfold mean
  push_cast
  rw [e]
  field_simp

theorem weightMass (hj : 0 < J) (hL : 32 * J ≤ L) :
    ∑ t ∈ range L, weight L J t = 2 * (L : ℝ) / modes L J := by
  have h := reproduceMean hj hL (by decide) hj (one_dvd L)
    (f := fun _ => 1) (fun _ => rfl)
  simpa only [mul_one, meanConst (show 0 < L by omega)] using h

end Tails
