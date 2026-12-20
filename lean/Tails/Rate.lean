import Tails.Markov

open Real Filter

namespace Tails

variable {δ G x q : ℝ} {R k : ℕ}

lemma saveSlack (hx : 0 < x) (hδ : 0 < δ) (hq : 0 ≤ q)
    (ht : entropy R ≤ x) :
    -(1-3*(q/x)) / 4 * entropy R + δ * entropy R ≤
      -(1-3*(q/x)) * (1/4-δ) * entropy R + 3*δ*q := by
  have h : (q / x) * x = q := div_mul_cancel₀ q hx.ne'
  have h₁ := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 3*δ*(q/x) by positivity)
  rw [mul_assoc (3*δ) (q/x) x, h] at h₁
  linarith only [h₁]

lemma powerRate (hx : 0 < x) (hδ : 0 < δ) (hq : 0 ≤ q)
    (hR : 0 < R) (ht : entropy R ≤ x)
    (hK : log (markConstant δ) ≤ δ/4 * log R)
    (hG : G+1 ≤ δ/2 * R)
    (hk₁ : (1-3*(q/x))*R/4 - δ*R/4 - (G+1) ≤ (k : ℝ)) (hk₂ : (k : ℝ) ≤ R) :
    (markConstant δ / R) ^ k ≤ stepRate δ x q R := by
  have hK₀ := markOne δ
  have hR₀ : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hlog := log_nonneg hR₀
  have h₁ := mul_le_mul_of_nonneg_right hk₁ hlog
  have h₂ := mul_le_mul_of_nonneg_right hG hlog
  have h₃ := (mul_le_mul_of_nonneg_right hk₂ (log_nonneg hK₀)).trans
    (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg R))
  have hp : 0 < markConstant δ := zero_lt_one.trans_le hK₀
  rw [stepRate, ← Real.log_le_iff_le_exp (by positivity), log_pow, log_div hp.ne'
    (by positivity)]
  refine le_trans ?_ (saveSlack hx hδ hq ht)
  unfold entropy
  linarith only [h₁, h₂, h₃]

lemma rateEventually (hδ : 0 < δ) (G : ℝ) :
    ∀ᶠ R : ℕ in atTop, log (markConstant δ) ≤ δ/4 * log R ∧ G+1 ≤ δ/2 * R := by
  filter_upwards [largeLog (4 * log (markConstant δ) / δ), largeNat (2*(G+1)/δ)]
    with R hk hg
  constructor
  · linarith only [(div_le_iff₀ hδ).mp hk]
  · linarith only [(div_le_iff₀ hδ).mp hg]

lemma stepRatePos (δ x q : ℝ) (R : ℕ) : 0 < stepRate δ x q R := exp_pos _

lemma stepSmall {B : ℕ} (h : R ≤ B) (hx : 0 < x) (hδ : 0 < δ)
    (hq : 0 ≤ q) (hu : 3*q ≤ x) :
    1 ≤ exp ((B : ℝ)^2) * stepRate δ x q R := by
  have h0 : entropy R ≤ (B : ℝ)^2 := by
    by_cases hR : R = 0
    · simp [entropy,hR]
    have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR)
    have hb : (R : ℝ) ≤ B := by exact_mod_cast h
    have hlog := Real.log_le_sub_one_of_pos hp
    exact (mul_le_mul_of_nonneg_left (show log R ≤ (R : ℝ) by linarith) hp.le).trans
      (by rw [← sq]; exact pow_le_pow_left₀ hp.le hb 2)
  obtain ⟨hl,hr⟩ := stripFraction hx hq hu
  rw [stepRate, ← Real.exp_add, Real.one_le_exp_iff]
  have hnn := entropyNonneg R
  linarith only [h0, hnn, mul_le_mul_of_nonneg_right hr hnn,
    mul_nonneg (mul_nonneg hl hδ.le) hnn, mul_nonneg hδ.le hq]

end Tails
