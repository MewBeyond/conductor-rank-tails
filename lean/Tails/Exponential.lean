import Tails.Partial

open Finset Real

namespace Tails

def ExponentialMoment (P : Model → ℝ) (r : Rank) (c : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 3 ≤ X →
    ∃ h : (family P X).Finite,
      X ^ (-(5/6 : ℝ)) * (∑ e ∈ h.toFinset, exp (c * r e * log (2 + r e))) ≤ K

variable {P : Model → ℝ} {r : Rank} {a c : ℝ}

theorem sumFromTail {K : ℝ} (hK : 0 < K) (hc : 0 < c) (ha : c < a) (s : Finset Model)
    (h : ∀ j : ℕ, ((s.filter (fun e => j ≤ r e)).card : ℝ) ≤ K * rate a j) :
    ∑ e ∈ s, rankWeight c (r e) ≤
      K * (exp (2*c+(a-c)*log 2) * (1 / (1-exp (-(a-c)*log 2)))) := by
  have hu : exp (-(a-c)*log 2) < 1 :=
    exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr ha))
      (log_pos (by norm_num)))
  rw [partialSummation s r]
  calc
    _ ≤ ∑ j ∈ range (s.sup r + 1), K * (exp (2*c+(a-c)*log 2) *
        exp (-(a-c)*log 2) ^ j) := by
      refine sum_le_sum fun j _ => ?_
      have hg (i : ℕ) : 0 ≤ rankWeight c i := (exp_pos _).le
      have h₁ := mul_le_mul (deltaBound hg j) (h j) (by positivity) (hg j)
      rw [mul_left_comm] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_left (momentDecay hc ha j) hK.le)
    _ ≤ _ := by
      rw [← mul_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (geometricBound (exp_pos _).le hu _) (exp_pos _).le) hK.le

theorem Uniform.moment (H : Uniform P r a) (hc : 0 < c) (ha : c < a) :
    ExponentialMoment P r c := by
  obtain ⟨K,hK,h⟩ := H
  let A := exp (2*c+(a-c)*log 2) * (1 / (1-exp (-(a-c)*log 2)))
  have hu : exp (-(a-c)*log 2) < 1 :=
    exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr ha))
      (log_pos (by norm_num)))
  have hp : 0 < A := mul_pos (exp_pos _) (div_pos zero_lt_one (sub_pos.mpr hu))
  refine ⟨K*A,mul_pos hK hp, ?_⟩
  intro X hX
  have hX' : 0 < X := by linarith
  have hx := log_le_log (by norm_num) hX
  have hf := finiteFromCount hX' (h _ hx 0)
  refine ⟨hf, normalize hX' ?_⟩
  refine sumFromTail (r := r) (mul_pos hK (sizeFactorPos _)) hc ha _ ?_
  intro j
  apply h _ hx j
  intro e he
  obtain ⟨he',hj⟩ := mem_filter.mp he
  have hev := hf.mem_toFinset.mp he'
  exact ⟨hev.1,by rw [exp_log hX']; exact hev.2,hj⟩

theorem heightMoment {N : Conductor} (H : EllipticRHExplicitBound N r)
    (hc : 0 < c) (ha : c < 1/4) : ExponentialMoment height r c := by
  have hδ : 0 < (1/4-c)/2 := by linarith
  exact (heightUniform H hδ).moment hc (by linarith)

end Tails
