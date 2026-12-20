import Tails.Fejer
import Tails.Moment
import Mathlib.Data.Nat.Factorial.Basic

open Finset

namespace Tails

noncomputable section

def Matches (L J : ℕ) (f : ℕ → ℝ) : Prop :=
  ∑ t ∈ range L, weight L J t * f t = (2 * L / (modes L J : ℝ)) * mean L f

lemma matchesSum {L J : ℕ} {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℝ)
    (h : ∀ i ∈ S, Matches L J (f i)) :
    Matches L J (fun t => ∑ i ∈ S, f i t) := by
  unfold Matches
  rw [meanSum, mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl h

variable {L J : ℕ} {z : ℝ} {S : Finset ℕ} {F : ℕ → ℕ → ℝ}

/-- At level n the auxiliary period s has budget s z^n ≤ J. -/
lemma transferAux (hj : 0 < J) (hL : 32 * J ≤ L) (hd : J.factorial ∣ L) (hz : 0 ≤ z)
    (hS : ∀ p ∈ S, 0 < p ∧ (p : ℝ) ≤ z)
    (hF : ∀ p ∈ S, Function.Periodic (F p) p)
    (n s : ℕ) (hs : 0 < s) (hb : s * z ^ n ≤ J) (g : ℕ → ℝ)
    (hg : Function.Periodic g s) :
    Matches L J (fun t => g t * (∑ p ∈ S, F p t) ^ n) := by
  induction n generalizing s g with
  | zero =>
    simp only [pow_zero, mul_one] at hb ⊢
    have hsj : s ≤ J := by exact_mod_cast hb
    exact reproduceMean hj hL hs hsj ((Nat.dvd_factorial hs hsj).trans hd) hg
  | succ n ih =>
    have e (t : ℕ) :
        g t * (∑ p ∈ S, F p t) ^ (n+1) =
        ∑ p ∈ S, (g t * F p t) * (∑ q ∈ S, F q t) ^ n := by
      rw [← sum_mul, ← mul_sum, pow_succ]
      ring
    simp_rw [e]
    apply matchesSum S (fun p t => (g t * F p t) * (∑ q ∈ S, F q t) ^ n)
    intro p hp
    obtain ⟨hp0,hpz⟩ := hS p hp
    refine ih (s*p) (Nat.mul_pos hs hp0) ?_ _ ?_
    · rw [Nat.cast_mul]
      have e' : (s : ℝ) * z * z ^ n = s * z ^ (n+1) := by ring
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpz (Nat.cast_nonneg s)) (pow_nonneg hz n)).trans
          (e'.le.trans hb)
    · intro t
      dsimp only
      rw [largerPeriod hg (dvd_mul_right s p) t,
        largerPeriod (hF p hp) (dvd_mul_left p s) t]

theorem transfer (hj : 0 < J) (hL : 32 * J ≤ L) (hd : J.factorial ∣ L) (hz : 0 ≤ z)
    (hS : ∀ p ∈ S, 0 < p ∧ (p : ℝ) ≤ z)
    (hF : ∀ p ∈ S, Function.Periodic (F p) p)
    {k : ℕ} (hb : z ^ (2*k) ≤ J) (I : Finset ℕ) (hi : ∀ t ∈ I, t ≤ J) :
    ∑ t ∈ I, (∑ p ∈ S, F p t) ^ (2*k) ≤
      32 * J * mean L (fun t => (∑ p ∈ S, F p t) ^ (2*k)) := by
  have ht := transferAux hj hL hd hz hS hF (2*k) 1 (by decide) (by simpa) (fun _ => 1)
    (fun _ => rfl)
  simp only [one_mul] at ht
  let f := fun t => (∑ p ∈ S, F p t) ^ (2*k)
  have hf (t) : 0 ≤ f t := by unfold f; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have ht' : ∑ t ∈ range L, weight L J t * f t = _ := ht
  calc
    _ ≤ ∑ t ∈ I, weight L J t * f t := by
      apply sum_le_sum
      intro t h
      have htj : |(t : ℤ)| ≤ J := by rw [Nat.abs_cast]; exact_mod_cast hi t h
      exact le_mul_of_one_le_left (hf t) (weightMajor hj hL htj)
    _ ≤ ∑ t ∈ range L, weight L J t * f t := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro t h
        rw [mem_range]
        have := hi t h
        omega
      exact fun t _ _ => mul_nonneg (weightNonneg _ _ _) (hf t)
    _ = _ := ht'
    _ ≤ _ := mul_le_mul_of_nonneg_right (massBound hj hL) (meanNonneg hf)

end
end Tails
