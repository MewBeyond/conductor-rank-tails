import Tails.Phase

open Finset

namespace Tails

def modes (L J : ℕ) := L / (8 * J)

variable {L J : ℕ}

lemma modeBounds (hj : 0 < J) (hL : 32 * J ≤ L) :
    4 ≤ modes L J ∧ modes L J * (8*J) ≤ L ∧ L ≤ modes L J * (16*J) := by
  have hj' : 0 < 8 * J := by omega
  have h1 : 4 ≤ modes L J := (Nat.le_div_iff_mul_le hj').mpr (by omega)
  refine ⟨h1, Nat.div_mul_le_self _ _, ?_⟩
  have hm : L < 8 * J * (modes L J + 1) := Nat.lt_mul_div_succ _ hj'
  calc
    L ≤ 8 * J * (modes L J + 1) := hm.le
    _ ≤ 8 * J * (2 * modes L J) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

noncomputable section

def partialWave (L J : ℕ) (t : ℤ) := ∑ j ∈ range (modes L J), phase L j t

def weight (L J : ℕ) (t : ℤ) : ℝ := 2 / (modes L J : ℝ) ^ 2 * ‖partialWave L J t‖ ^ 2

lemma weightNonneg (L J : ℕ) (t : ℤ) : 0 ≤ weight L J t := by unfold weight; positivity

lemma weightPeriodic (hL : 0 < L) (J : ℕ) : Function.Periodic (weight L J) (L : ℤ) := by
  intro t
  have e : partialWave L J (t + L) = partialWave L J t :=
    sum_congr rfl (fun j _ => phase_period hL j t)
  rw [weight, weight, e]

lemma phaseReal (L : ℕ) (j t : ℤ) :
    (phase L j t).re = Real.cos ((j : ℝ) * t / L * (2 * Real.pi)) := by
  rw [← Complex.exp_ofReal_mul_I_re, phase]
  push_cast
  ring_nf

lemma phaseMajor (hj : 0 < J) (hL : 32 * J ≤ L)
    {j : ℕ} (hm : j ∈ range (modes L J)) {t : ℤ} (ht : |t| ≤ J) :
    Real.sqrt 2 / 2 ≤ (phase L j t).re := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have h₀ : j * (8 * J) ≤ L :=
    (Nat.mul_le_mul_right _ (mem_range.mp hm).le).trans (modeBounds hj hL).2.1
  have hs : (j : ℝ) * (8 * |(t : ℝ)|) ≤ L := by
    have h' : |(t : ℝ)| ≤ J := by exact_mod_cast ht
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h' (by norm_num : (0 : ℝ) ≤ 8))
      (Nat.cast_nonneg j)).trans (by exact_mod_cast h₀)
  rw [phaseReal, ← Real.cos_pi_div_four, ← Real.cos_abs ((↑(j : ℤ) : ℝ) * t / L * (2 * Real.pi))]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  rw [abs_mul, abs_div, abs_mul, Int.cast_natCast, Nat.abs_cast, Nat.abs_cast,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  field_simp
  nlinarith only [hs, mul_le_mul_of_nonneg_right hs Real.pi_pos.le]

theorem weightMajor (hj : 0 < J) (hL : 32 * J ≤ L)
    {t : ℤ} (ht : |t| ≤ J) : 1 ≤ weight L J t := by
  have h4 := (modeBounds hj hL).1
  have hp : 0 < (modes L J : ℝ) := by exact_mod_cast (show 0 < modes L J by omega)
  have lo : (modes L J : ℝ) * (Real.sqrt 2 / 2) ≤ ‖partialWave L J t‖ :=
    calc
      _ = ∑ _i ∈ range (modes L J), Real.sqrt 2 / 2 := by
        rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (partialWave L J t).re := by
        rw [partialWave, Complex.re_sum]
        exact sum_le_sum fun j h => phaseMajor hj hL h ht
      _ ≤ _ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hsq := pow_le_pow_left₀ (by positivity) lo 2
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  rw [weight, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hsq]

theorem massBound (hj : 0 < J) (hL : 32 * J ≤ L) :
    2 * (L : ℝ) / modes L J ≤ 32 * J := by
  have h4 := (modeBounds hj hL).1
  have hp : 0 < (modes L J : ℝ) := by exact_mod_cast (show 0 < modes L J by omega)
  have ha : (L : ℝ) ≤ modes L J * (16 * (J : ℝ)) := by exact_mod_cast (modeBounds hj hL).2.2
  rw [div_le_iff₀ hp]
  linarith only [ha]

end
end Tails
