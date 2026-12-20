import Tails.Chebyshev

open Finset Real

namespace Tails

variable {S : Finset ℕ} {z : ℝ}

/-- Both elementary weighted prime bounds, including nonintegral cutoffs. -/
theorem primeSums (hz : 1 ≤ z) (hp : ∀ p ∈ S, Nat.Prime p ∧ (p : ℝ) ≤ z) :
    (∑ p ∈ S, log p / p) ≤ 12 * log z ∧ (∑ p ∈ S, log p / √p) ≤ 24 * √z := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, z ≤ n := ⟨_, Nat.le_ceil z⟩
  induction n generalizing z S with
  | zero => simp only [Nat.cast_zero] at hn; linarith
  | succ n ih =>
    by_cases h : z < 2
    · have he : S = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p h'
        have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast (hp p h').1.two_le
        exact h.not_ge (h₂.trans (hp p h').2)
      rw [he, sum_empty, sum_empty]
      exact ⟨mul_nonneg (by norm_num) (log_nonneg hz), by positivity⟩
    have hz' : 1 ≤ z/2 := by linarith
    have hn' : z/2 ≤ n := by push_cast at hn; linarith
    obtain ⟨u,v⟩ := ih (S := S.filter (fun p => (p : ℝ) ≤ z/2)) hz' (fun p ht =>
      ⟨(hp p (mem_filter.mp ht).1).1, (mem_filter.mp ht).2⟩) hn'
    obtain ⟨w,x⟩ := halfRange (S := S.filter (fun p => ¬(p : ℝ) ≤ z/2)) hz (fun p ht =>
      ⟨(hp p (mem_filter.mp ht).1).1, lt_of_not_ge (mem_filter.mp ht).2,
        (hp p (mem_filter.mp ht).1).2⟩)
    have hz0 : 0 < z := by linarith
    rw [Real.log_div hz0.ne' (by norm_num)] at u
    have hs : √(z/2) ≤ 3/4 * √z := by
      apply Real.sqrt_le_iff.mpr
      rw [mul_pow, Real.sq_sqrt hz0.le]
      exact ⟨by positivity, by linarith⟩
    constructor
    · rw [← sum_filter_add_sum_filter_not S (fun p => (p : ℝ) ≤ z/2)]
      exact (add_le_add u w).trans (by linarith [logTwoLower])
    · rw [← sum_filter_add_sum_filter_not S (fun p => (p : ℝ) ≤ z/2)]
      exact (add_le_add v x).trans (by linarith)

theorem divisorSum {D : ℕ} (hD : 0 < D) (hp : ∀ p ∈ S, Nat.Prime p ∧ p ∣ D) :
    ∑ p ∈ S, log p / √p ≤ 25 * √(1 + log D) := by
  let y := 1 + log D
  have hy : 1 ≤ y := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hD))
  have hy' : 0 < y := by linarith
  let T := S.filter (fun p : ℕ => ¬(p : ℝ) ≤ y)
  have h₁ := (primeSums (S := S.filter (fun p => (p : ℝ) ≤ y)) hy (fun p h =>
    ⟨(hp p (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩)).2
  have h₂ : ∑ p ∈ T, log p ≤ log D := by
    apply primeLeLog (S := T) (fun p h => (hp p (mem_filter.mp h).1).1) hD
    exact prod_primes_dvd _ (fun p h => (hp p (mem_filter.mp h).1).1.prime)
      (fun p h => (hp p (mem_filter.mp h).1).2)
  have h₃ : ∑ p ∈ T, log p / √p ≤ √y := by
    calc
      _ ≤ ∑ p ∈ T, (log p) * (√y)⁻¹ := by
        refine sum_le_sum fun p h => ?_
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (logPrime (hp p (mem_filter.mp h).1).1)
          (sqrt_pos_of_pos hy') (sqrt_le_sqrt (lt_of_not_ge (mem_filter.mp h).2).le)
      _ ≤ _ := by
        rw [← sum_mul, ← div_eq_mul_inv, div_le_iff₀ (sqrt_pos_of_pos hy'), mul_self_sqrt hy'.le]
        exact h₂.trans (le_add_of_nonneg_left (by norm_num))
  rw [← sum_filter_add_sum_filter_not S (fun p => (p : ℝ) ≤ y)]
  exact (add_le_add h₁ h₃).trans (by unfold y; linarith)

end Tails
