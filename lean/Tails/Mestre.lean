import Tails.Detect

open Real Finset Filter

namespace Tails

lemma trivialPrimeSum {z : ℝ} (hz : 2 ≤ z) (A B : ℤ) :
    |score z 1 A B| ≤ 48 * √z := by
  have hu := (primeSums (S := primes z 1) (by linarith : 1 ≤ z) fun p h =>
    ⟨(primeInfo hz h).1, (primeInfo hz h).2.2.2⟩).2
  calc
    _ ≤ ∑ p ∈ primes z 1, |coeff z p * lam p A B| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ primes z 1, (log p / √p) * 2 := by
      refine sum_le_sum fun p h => ?_
      obtain ⟨hp,hg,_⟩ := primeInfo hz h
      obtain ⟨h₀,hc⟩ := coeffBound hz h
      rw [abs_mul, abs_of_nonneg h₀]
      exact mul_le_mul hc (lamBound hp (by omega) _ _) (abs_nonneg _) (h₀.trans hc)
    _ ≤ _ := by rw [← sum_mul]; linarith

/-- The second clause of the analytic input already follows from the first.
At cutoff R² the cost of the prime sum is linear in R. -/
theorem mestre {N : Conductor} {r : Rank}
    (raw : ∃ C : ℝ, 0 ≤ C ∧ ∀ e, Good e → ∀ z : ℝ, 2 ≤ z →
      (r e : ℝ) * log z ≤ log (conductor N e) + C * log z + 2 * |score z 1 e.1 e.2|) :
    EllipticRHExplicitBound N r := by
  refine ⟨raw, ?_⟩
  obtain ⟨C,hC,h⟩ := raw
  intro ν hν
  have hb := largeLog ((1/2+ν)*(2*C+96)/(2*ν))
  obtain ⟨m,hm⟩ := eventually_atTop.1 hb
  have hv : 0 < 1/2 + ν := by positivity
  have hl : 0 ≤ log 32 := log_nonneg (by norm_num)
  refine ⟨(m : ℝ)^2+(1/2+ν)*log 32, by positivity, ?_⟩
  intro X hX R hR e he hn hr
  have hr2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hr0 : 0 < (R : ℝ) := by linarith
  have hlr : log R ≤ R := by linarith [log_le_sub_one_of_pos hr0]
  have hx0 : 0 ≤ log X := log_nonneg (by linarith)
  unfold entropy
  rcases le_total m R with hmR | hmR
  · have hz : (2 : ℝ) ≤ (R : ℝ)^2 := by nlinarith
    have hc := h e he _ hz
    have hs := trivialPrimeSum hz e.1 e.2
    rw [sqrt_sq hr0.le] at hs
    rw [Real.log_pow, Nat.cast_ofNat] at hc
    have ha := log_le_log (conductorPos N he) hn
    rw [log_mul (by norm_num) (by linarith : X ≠ 0)] at ha
    have hu : 2 * ((R : ℝ) * log R) ≤ log 32 + log X + (2*C+96)*R := by
      have hrl := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr : (R : ℝ) ≤ r e)
        (log_nonneg (by linarith : 1 ≤ (R : ℝ)))
      linarith only [hrl, hc, hs, ha, mul_le_mul_of_nonneg_left hlr hC]
    have hlarge := (div_le_iff₀ (by positivity : 0 < 2*ν)).mp (hm R hmR)
    linarith only [mul_le_mul_of_nonneg_left hu hv.le,
      mul_le_mul_of_nonneg_right hlarge hr0.le, sq_nonneg (m : ℝ)]
  · have h₁ : (R : ℝ)^2 ≤ (m : ℝ)^2 :=
      pow_le_pow_left₀ hr0.le (by exact_mod_cast hmR) _
    linarith only [h₁, mul_le_mul_of_nonneg_left hlr hr0.le, mul_nonneg hv.le hx0,
      mul_nonneg hv.le hl]

end Tails
