import Tails.Models

open Real Filter

namespace Tails

noncomputable section

def scale (δ x : ℝ) (R : ℕ) : ℝ := (1 + δ) * x / R

variable {N : Conductor} {r : Rank} {δ M x : ℝ} {R : ℕ}

lemma largeNat (b : ℝ) : ∀ᶠ R : ℕ in atTop, b ≤ (R : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)

lemma largeLog (b : ℝ) : ∀ᶠ R : ℕ in atTop, b ≤ log R :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop b)

lemma largeEvent (H : EllipticRHExplicitBound N r) :
    ∀ᶠ R : ℕ in atTop, ∀ x : ℝ, log 3 ≤ x → ∀ e, Eligible N r x R e →
      (R : ℝ) ≤ entropy R ∧ entropy R ≤ x := by
  obtain ⟨B,_,hc⟩ := H.cut (by norm_num : (0 : ℝ) < 1/4)
  filter_upwards [eventually_ge_atTop (2 : ℕ), largeLog 1, largeNat (4*B)]
    with R hR hl hb x hx e he
  have ht : (R : ℝ) ≤ entropy R := le_mul_of_one_le_right (by positivity) hl
  exact ⟨ht, by linarith only [ht, hb, hc x hx R hR e he]⟩

lemma scaleLower (hδ : 0 < δ) (hR : 0 < R) (hx : (R : ℝ) ≤ x) :
    1 ≤ scale δ x R := by
  rw [scale, le_div_iff₀ (by positivity)]
  have h0 : 0 < (R : ℝ) := by positivity
  nlinarith

lemma scaleEq (hR : 0 < R) (δ x : ℝ) : scale δ x R * R = (1+δ)*x :=
  div_mul_cancel₀ _ (by positivity)

lemma detectorError (hδ : 0 < δ) (M C : ℝ) :
    ∀ᶠ R : ℕ in atTop, ∀ x : ℝ, (R : ℝ) ≤ x →
      log 32 + C * scale δ x R + 100 * √(1+M*x) ≤ δ*x/2 := by
  filter_upwards [largeNat 1, largeNat (8 * log 32 / δ), largeNat (8 * C * (1+δ) / δ),
    largeNat (400^2 * (1+M) / δ^2)] with R h1 h2 h3 h4 x hx
  have hR : 0 < (R : ℝ) := by linarith
  have hx0 : 0 < x := hR.trans_le hx
  have a : log 32 ≤ δ*x/8 := by linarith only [(div_le_iff₀ hδ).mp (h2.trans hx)]
  have b : C * scale δ x R ≤ δ*x/8 := by
    rw [scale, ← mul_div_assoc, div_le_iff₀ hR]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp h3) hx0.le]
  have c : √(1+M*x) ≤ δ*x/400 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    linarith only [h1, hx, mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (sq_pos_of_pos hδ)).mp (h4.trans hx)) hx0.le]
  linarith only [a,b,c]

theorem detect (H : EllipticRHExplicitBound N r) (hδ : 0 < δ) (M : ℝ) :
    ∀ᶠ R : ℕ in atTop, ∀ x : ℝ, log 3 ≤ x → ∀ D : ℕ, 0 < D → log D ≤ M*x →
      ∀ e, Eligible N r x R e →
        2 ≤ exp (scale δ x R) ∧ δ*x/4 ≤ |score (exp (scale δ x R)) D e.1 e.2| := by
  obtain ⟨C,_,heq⟩ := H.1
  filter_upwards [largeEvent H, detectorError hδ M C, eventually_gt_atTop (0 : ℕ)]
    with R ht herr hR x hx D hD hd e he
  obtain ⟨hr,hb⟩ := ht x hx e he
  have hy := scaleLower hδ hR (hr.trans hb)
  have hz : 2 ≤ exp (scale δ x R) := (log_le_iff_le_exp (by norm_num)).mp (logTwoUpper.trans hy)
  refine ⟨hz, ?_⟩
  have hu := log_le_log (conductorPos N he.1) he.2.1
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at hu
  have hcrit := heq e he.1 _ hz
  rw [log_exp] at hcrit
  have hdif := (abs_sub_abs_le_abs_sub _ _).trans (omitted hz hD e.1 e.2)
  have hs := Real.sqrt_le_sqrt (add_le_add (le_refl 1) hd)
  have hrk := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he.2.2 : (R : ℝ) ≤ r e)
    (zero_le_one.trans hy)
  rw [scaleEq hR] at hrk
  linarith only [herr x (hr.trans hb), hu, hcrit, hdif, hs, hrk]

end
end Tails
