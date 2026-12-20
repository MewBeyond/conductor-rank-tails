import Tails.Short
import Tails.Order

open Finset Real

namespace Tails

noncomputable section

def markConstant (δ : ℝ) := 1 + 16 * shortConstant * (1+δ)^2 / δ^2

lemma markOne (δ : ℝ) : 1 ≤ markConstant δ := by
  have := shortConstantPos
  exact le_add_of_nonneg_right (by positivity)

variable {x δ : ℝ} {R k J D : ℕ}

lemma markRatio (hx : 0 < x) (hδ : 0 < δ) (hR : 0 < R) (hk : (k : ℝ) ≤ R) :
    shortConstant * k * scale δ x R ^ 2 / (δ*x/4)^2 ≤ markConstant δ / R := by
  have hc := shortConstantPos
  calc
    _ ≤ shortConstant * R * scale δ x R ^ 2 / (δ*x/4)^2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk hc.le) (by positivity)) (by positivity)
    _ = (16 * shortConstant * (1+δ)^2 / δ^2) / R := by
      unfold scale
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem markov (hx : 0 < x) (hδ : 0 < δ) (hR : 0 < R)
    (hj : 0 < J) (hju : log J ≤ 2*x) (hy : 1 ≤ scale δ x R)
    (hz : 2 ≤ exp (scale δ x R))
    (A B : ℤ) (D : ℕ) (I : Finset ℕ) (hi : ∀ t ∈ I, t ≤ J)
    (he : ∀ t ∈ I, δ*x/4 ≤ |score (exp (scale δ x R)) D A (point B D t)|) :
    (I.card : ℝ) ≤ 32 * J * (markConstant δ / R) ^ momentOrder δ x R J := by
  let k := momentOrder δ x R J
  have hk : (k : ℝ) ≤ R := orderUpper hx hδ hR hj hju
  have h := shortMoment hj hz (orderFits hy hj) A B D I hi
  rw [log_exp] at h
  have hlow : (I.card : ℝ) * ((δ*x/4)^2)^k ≤
      32 * J * (shortConstant * k * scale δ x R ^ 2)^k := by
    apply le_trans _ h
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi' => ?_
    have hv := pow_le_pow_left₀ (by positivity) (he i hi') 2
    rw [sq_abs] at hv
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hv k
  apply le_trans ((le_div_iff₀ (by positivity)).mpr hlow)
  rw [mul_div_assoc, ← div_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := shortConstantPos
  exact pow_le_pow_left₀ (by positivity) (markRatio hx hδ hR hk) k

end
end Tails
