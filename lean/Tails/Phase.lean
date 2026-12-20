import Tails.Period
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

open Finset
open scoped ComplexConjugate

namespace Tails

noncomputable section

def phase (L : ℕ) (a t : ℤ) : ℂ :=
  Complex.exp (((a : ℂ) * t / L) * (2 * Real.pi * Complex.I))

lemma phase_add (L : ℕ) (a t s : ℤ) :
    phase L a (t+s) = phase L a t * phase L a s := by
  rw [phase, phase, phase, ← Complex.exp_add, Int.cast_add]
  congr 1
  ring

lemma phase_diff (L : ℕ) (a b t : ℤ) :
    phase L a t * conj (phase L b t) = phase L (a-b) t := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_div₀, map_intCast, map_natCast, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, Int.cast_sub]
  ring

lemma phase_zero (L : ℕ) (t : ℤ) : phase L 0 t = 1 := by simp [phase]

lemma phase_period {L : ℕ} (hL : 0 < L) (a : ℤ) :
    Function.Periodic (phase L a) (L : ℤ) := by
  intro t
  rw [phase_add, show phase L a L = 1 by
    rw [phase, Int.cast_natCast, mul_div_cancel_right₀ _ (by exact_mod_cast hL.ne'),
      Complex.exp_int_mul_two_pi_mul_I], mul_one]

lemma phase_ne {L : ℕ} {a t : ℤ} (hn : a * t ≠ 0) (hs : |a * t| < L) :
    phase L a t ≠ 1 := by
  intro hh
  obtain ⟨n, he⟩ := Complex.exp_eq_one_iff.mp hh
  have hL : (0 : ℤ) < L := lt_of_le_of_lt (abs_nonneg _) hs
  have hl : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h₀ := mul_right_cancel₀ (mul_ne_zero
    (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hπ) Complex.I_ne_zero) he
  have h : a * t = n * L := by exact_mod_cast (div_eq_iff hl).mp h₀
  have h1 : 1 ≤ |n| := by
    have : n ≠ 0 := by intro e; rw [h,e,zero_mul] at hn; exact hn rfl
    exact Int.add_one_le_of_lt (abs_pos.mpr this)
  rw [h, abs_mul, abs_of_pos hL] at hs
  exact (not_lt.mpr (le_mul_of_one_le_left hL.le h1)) hs

theorem modeCancels {L s : ℕ} {a : ℤ} {f : ℕ → ℂ}
    (hs : 0 < s) (hd : s ∣ L) (hf : Function.Periodic f s)
    (ha : a ≠ 0) (hsize : |a * s| < L) :
    ∑ t ∈ range L, phase L a t * f t = 0 := by
  have hL : 0 < L := by exact_mod_cast (abs_nonneg _).trans_lt hsize
  let g := fun t : ℕ => phase L a t * f t
  have hg : Function.Periodic g L := by
    intro t
    unfold g
    rw [Nat.cast_add, phase_period hL a _, largerPeriod hf hd t]
  have e : phase L a s * ∑ t ∈ range L, g t = ∑ t ∈ range L, g t := by
    rw [mul_sum]
    refine Eq.trans ?_ (completeShift hg s)
    refine sum_congr rfl fun t _ => ?_
    unfold g
    rw [Nat.cast_add, phase_add, hf t]
    ring
  exact (mul_eq_zero.mp (show (phase L a s - 1) * (∑ t ∈ range L, g t) = 0 by
    rw [sub_mul, one_mul, e, sub_self])).resolve_left
      (sub_ne_zero.mpr (phase_ne (mul_ne_zero ha (by exact_mod_cast hs.ne')) hsize))

end
end Tails
