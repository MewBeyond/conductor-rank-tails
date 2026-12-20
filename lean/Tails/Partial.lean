import Tails.Tails

open Finset Real

namespace Tails

lemma geometricBound {z : ℝ} (hz : 0 ≤ z) (h : z < 1) (m : ℕ) :
    ∑ j ∈ range m, z ^ j ≤ 1 / (1-z) := by
  rw [le_div_iff₀ (sub_pos.mpr h), geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hz _)

def delta (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => g 0
  | n+1 => g (n+1) - g n

lemma deltaSum (g : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (n+1), delta g j = g n := by
  induction n with
  | zero => simp [delta]
  | succ n ih => rw [sum_range_succ, ih, delta, add_sub_cancel]

lemma deltaBound {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) (j : ℕ) : delta g j ≤ g j := by
  cases j with
  | zero => exact le_rfl
  | succ n => exact sub_le_self _ (hg n)

lemma truncateDelta (g : ℕ → ℝ) {n M : ℕ} (h : n ≤ M) :
    g n = ∑ j ∈ range (M+1), if j ≤ n then delta g j else 0 := by
  have he : (range (M+1)).filter (fun j => j ≤ n) = range (n+1) := by
    ext j
    rw [mem_filter,mem_range,mem_range]
    omega
  rw [← sum_filter, he, deltaSum]

theorem partialSummation {α : Type*} (s : Finset α) (r : α → ℕ) (g : ℕ → ℝ) :
    ∑ e ∈ s, g (r e) =
      ∑ j ∈ range (s.sup r + 1), delta g j * ((s.filter (fun e => j ≤ r e)).card : ℝ) := by
  calc
    _ = ∑ e ∈ s, ∑ j ∈ range (s.sup r + 1), if j ≤ r e then delta g j else 0 :=
      sum_congr rfl (fun _ he => truncateDelta g (le_sup he))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

noncomputable def rankWeight (c : ℝ) (j : ℕ) := exp (c * j * log (2 + j))

lemma logShift (j : ℕ) : j * log (2+j) ≤ entropy j + 2 := by
  by_cases hj : j = 0
  · simp [entropy,hj]
  have h : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
  have e := Real.log_le_sub_one_of_pos (show 0 < (2+(j : ℝ))/j by positivity)
  rw [log_div (by positivity) h.ne', div_sub_one h.ne'] at e
  have := (le_div_iff₀ h).mp e
  unfold entropy
  linarith

lemma logGrowth (j : ℕ) : j * log 2 - log 2 ≤ entropy j := by
  rcases lt_or_ge j 2 with h | h
  · have h₁ : (j : ℝ) ≤ 1 := by exact_mod_cast (show j ≤ 1 by omega)
    exact (sub_nonpos.mpr (mul_le_of_le_one_left
      (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) h₁)).trans (entropyNonneg _)
  · exact (sub_le_self _ (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).trans
      (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (by exact_mod_cast h))
        (Nat.cast_nonneg j))

lemma momentDecay {a c : ℝ} (hc : 0 < c) (ha : c < a) (j : ℕ) :
    rankWeight c j * rate a j ≤
      exp (2*c + (a-c)*log 2) * exp (-(a-c)*log 2) ^ j := by
  rw [rankWeight,rate, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (logShift j) hc.le,
    mul_le_mul_of_nonneg_left (logGrowth j) (sub_nonneg.mpr ha.le)]

end Tails
