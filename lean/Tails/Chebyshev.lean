import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset Real

namespace Tails

variable {S : Finset ℕ} {z : ℝ}

lemma logTwoLower : (1 : ℝ) / 2 ≤ log 2 := by
  linarith [one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma logTwoUpper : Real.log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma primeLeLog (hp : ∀ p ∈ S, Nat.Prime p) {D : ℕ} (hD : 0 < D)
    (hprod : (∏ p ∈ S, p) ∣ D) : ∑ p ∈ S, log p ≤ log D := by
  have h₁ : 0 < ∏ p ∈ S, p := prod_pos fun i h => (hp i h).pos
  have h₂ := Nat.le_of_dvd hD hprod
  have e : log (∏ p ∈ S, (p : ℝ)) = ∑ p ∈ S, log p :=
    log_prod _ _ (fun i h => by exact_mod_cast (hp i h).ne_zero)
  rw [← e, ← Nat.cast_prod]
  exact log_le_log (by exact_mod_cast h₁) (by exact_mod_cast h₂)

theorem chebyshev (hz : 0 ≤ z) (hp : ∀ p ∈ S, Nat.Prime p ∧ (p : ℝ) ≤ z) :
    ∑ p ∈ S, log p ≤ 3 * z := by
  have hs : S ⊆ (range (⌊z⌋₊ + 1)).filter Nat.Prime := by
    intro p h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ.mpr (Nat.le_floor (hp p h).2)), (hp p h).1⟩
  have h := primeLeLog (fun p h => (hp p h).1) (primorial_pos ⌊z⌋₊)
    (prod_dvd_prod_of_subset _ _ (fun p => p) hs)
  have he := log_le_log (show 0 < (primorial ⌊z⌋₊ : ℝ) by exact_mod_cast primorial_pos _)
    (show (primorial ⌊z⌋₊ : ℝ) ≤ (4 : ℝ) ^ ⌊z⌋₊ by exact_mod_cast primorial_le_4_pow _)
  rw [log_pow] at he
  have h4 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact (h.trans he).trans (by
    rw [mul_comm]
    exact mul_le_mul h4 (Nat.floor_le hz) (by positivity) (by norm_num))

lemma logPrime {p : ℕ} (hp : p.Prime) : 0 ≤ log p :=
  log_nonneg (by exact_mod_cast hp.one_lt.le)

lemma halfRange (hz : 1 ≤ z)
    (hp : ∀ p ∈ S, Nat.Prime p ∧ z/2 < p ∧ (p : ℝ) ≤ z) :
    (∑ p ∈ S, log p / p) ≤ 6 ∧ (∑ p ∈ S, log p / √p) ≤ 6 * √z := by
  have hz' : 0 < z := by linarith
  have h := chebyshev hz'.le (S := S) (fun p h => ⟨(hp p h).1, (hp p h).2.2⟩)
  have h₁ : ∑ p ∈ S, log p / p ≤ 6 := by
    apply (mul_le_mul_iff_right₀ hz').mp
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ S, 2 * log p := by
        apply sum_le_sum
        intro p h'
        obtain ⟨hpr,hz2,_⟩ := hp p h'
        rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast hpr.pos)]
        linarith only [mul_le_mul_of_nonneg_right hz2.le (logPrime hpr)]
      _ ≤ _ := by rw [← mul_sum]; linarith
  refine ⟨h₁, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg z))
  rw [sum_mul]
  apply sum_le_sum
  intro p h'
  obtain ⟨hpr,_,hpz⟩ := hp p h'
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
  calc
    _ = log p / p * √p := by
      rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) hp0.ne', mul_assoc, mul_self_sqrt hp0.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hpz) (div_nonneg (logPrime hpr) hp0.le)

end Tails
