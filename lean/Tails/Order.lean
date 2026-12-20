import Tails.Detect

open Real

namespace Tails

noncomputable section

def momentOrder (δ x : ℝ) (R J : ℕ) := ⌊log J / (2 * scale δ x R)⌋₊

def stepRate (δ x q : ℝ) (R : ℕ) :=
  exp (-(1-3*(q/x)) * (1/4-δ) * entropy R + 3*δ*q)

variable {δ x q G : ℝ} {R J : ℕ}

lemma stripFraction (hx : 0 < x) (hq : 0 ≤ q) (hu : 3*q ≤ x) :
    0 ≤ 1-3*(q/x) ∧ 1-3*(q/x) ≤ 1 := by
  rw [← mul_div_assoc]
  exact ⟨sub_nonneg.mpr ((div_le_one hx).mpr hu), sub_le_self _ (by positivity)⟩

lemma orderFits (hy : 1 ≤ scale δ x R) (hj : 0 < J) :
    exp (scale δ x R) ^ (2 * momentOrder δ x R J) ≤ J := by
  have hj' : 1 ≤ (J : ℝ) := by exact_mod_cast hj
  have hy' : 0 < scale δ x R := by linarith
  have hf := Nat.floor_le (div_nonneg (log_nonneg hj') (by positivity : 0 ≤ 2 * scale δ x R))
  rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le (by positivity)]
  unfold momentOrder
  push_cast
  linarith only [(le_div_iff₀ (by positivity : 0 < 2 * scale δ x R)).mp hf]

lemma orderUpper (hx : 0 < x) (hδ : 0 < δ) (hR : 0 < R) (hj : 0 < J)
    (hu : log J ≤ 2*x) : (momentOrder δ x R J : ℝ) ≤ R := by
  have hj' : 1 ≤ (J : ℝ) := by exact_mod_cast hj
  have hy : 0 < scale δ x R := by unfold scale; positivity
  refine (Nat.floor_le (div_nonneg (log_nonneg hj') (by positivity))).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [hu, scaleEq hR δ x, mul_pos hδ hx]

theorem orderFloor (hx : 0 < x) (hδ : 0 < δ) (hR : 0 < R) (hy : 1 ≤ scale δ x R)
    (hG : 0 ≤ G) (hl : (x-3*q)/2-G ≤ log J) :
    (1-3*(q/x))*R/(4*(1+δ)) - (G+1) ≤ (momentOrder δ x R J : ℝ) := by
  have hy' : 0 < scale δ x R := by linarith
  have a : G / (2 * scale δ x R) ≤ G :=
    div_le_self hG (by linarith)
  have b := div_le_div_of_nonneg_right hl (by positivity : 0 ≤ 2 * scale δ x R)
  rw [sub_div, show (x-3*q)/2/(2 * scale δ x R) = (1-3*(q/x))*R/(4*(1+δ)) by
    unfold scale
    field_simp
    ring] at b
  unfold momentOrder
  linarith only [a,b,Nat.lt_floor_add_one (log J / (2 * scale δ x R))]

lemma orderLower (hx : 0 < x) (hδ : 0 < δ) (hR : 0 < R) (hy : 1 ≤ scale δ x R)
    (hG : 0 ≤ G) (hl : (x-3*q)/2-G ≤ log J) (hq : 0 ≤ q) (hu : 3*q ≤ x) :
    (1-3*(q/x))*R/4 - δ*R/4 - (G+1) ≤ (momentOrder δ x R J : ℝ) := by
  have h := (stripFraction hx hq hu).2
  apply le_trans _ (orderFloor hx hδ hR hy hG hl)
  apply sub_le_sub (b := (1-3*(q/x))*R/(4*(1+δ))) _ le_rfl
  have a := mul_le_mul_of_nonneg_right h (show 0 ≤ δ*R by positivity)
  rw [le_div_iff₀ (by positivity)]
  linarith only [a, mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg (α := ℝ) R)]

end
end Tails
