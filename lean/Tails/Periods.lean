import Tails.Width

open Real

namespace Tails

noncomputable section

def factor : ℝ := 64 * localFactor

def logBudget := 4 * log factor + 2

lemma factorLarge : 64 ≤ factor := by
  have h : (1 : ℝ) ≤ localFactor := by exact_mod_cast localFactorPos
  exact le_mul_of_one_le_right (by norm_num) h

lemma factorPos : 0 < factor := lt_of_lt_of_le (by norm_num) factorLarge

lemma factorLog : 0 ≤ log factor := Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 64).trans factorLarge)

variable {x q : ℝ} {d : ℕ}

lemma periodARange (hd : Within q d) :
    1 ≤ (periodA d : ℝ) ∧ (periodA d : ℝ) ≤ factor * exp q := by
  refine ⟨by exact_mod_cast periodAPos hd.1, ?_⟩
  rw [periodA, Nat.cast_mul, factor]
  linarith only [mul_le_mul_of_nonneg_left hd.2 (Nat.cast_nonneg (α := ℝ) localFactor)]

lemma periodBCast (d : ℕ) : (periodB d : ℝ) = (periodA d : ℝ) * d := by
  rw [periodA, periodB]
  push_cast
  ring

lemma widthRatio (hd : Within q d) (x : ℝ) :
    width x q d / periodB d = exp ((x-q)/2) / periodA d := by
  have h := hd.1
  have ha := periodAPos h
  rw [width, periodBCast]
  field_simp

lemma modulusLog (hx : log 3 ≤ x) (hu : 3*q ≤ x) (hd : Within q d) :
    log (periodB d) ≤ logBudget * x := by
  have h1 := (periodARange hd).2
  have h2 := (hd.2).trans (mul_le_mul_of_nonneg_right factorLarge (exp_pos q).le)
  have h3 : (periodB d : ℝ) ≤ (factor * exp q)^2 := by
    rw [periodBCast, sq]
    exact mul_le_mul h1 h2 (by positivity) (mul_nonneg factorPos.le (exp_pos _).le)
  have h := log_le_log (show 0 < (periodB d : ℝ) by exact_mod_cast periodBPos hd.1) h3
  rw [Real.log_pow, log_mul factorPos.ne' (exp_pos _).ne', log_exp, Nat.cast_ofNat] at h
  unfold logBudget
  have h0 := mul_le_mul_of_nonneg_right (lowerX hx) factorLog
  linarith only [hu,h,h0,lowerX hx]

lemma indexLower (x : ℝ) (hd : Within q d) :
    (x-3*q)/2-log factor ≤ log (widthIndex x q d) := by
  have ha := periodAPos hd.1
  have hh := capacityPos (width x q d) (periodB d)
  rw [widthIndex, le_log_iff_exp_le (by positivity), exp_sub, exp_log factorPos]
  apply le_trans _ (capacityLower _ _)
  rw [widthRatio hd]
  apply (div_le_div_iff₀ factorPos (by positivity)).mpr
  have ht : exp ((x-3*q)/2) * exp q = exp ((x-q)/2) := by rw [← exp_add]; ring_nf
  have h := mul_le_mul_of_nonneg_left (periodARange hd).2 (exp_pos ((x-3*q)/2)).le
  linarith only [h, congrArg (fun y => y * factor) ht]

lemma indexUpper (hq : 0 ≤ q) (hx : log 3 ≤ x) (hd : Within q d) :
    log (widthIndex x q d) ≤ 2*x := by
  apply logIndexUpper hx (capacityPos _ _)
  apply le_trans (capacityUpper (widthPos x q hd.1).le _)
  rw [widthRatio hd]
  have hh := div_le_self (exp_pos ((x-q)/2)).le (periodARange hd).1
  have h := exp_le_exp.mpr (show (x-q)/2 ≤ x/2 by linarith)
  linarith only [hh,h,expHalfOne (xPos hx).le]

theorem periodCost (hu : 3*q ≤ x) (hd : Within q d) :
    (periodB d : ℝ) * widthIndex x q d ≤ (factor+1) * width x q d := by
  have hf := factorPos
  have h := exp_le_exp.mpr (show q ≤ (x-q)/2 by linarith)
  have hh := (periodARange hd).2.trans (mul_le_mul_of_nonneg_left h hf.le)
  have hb : (periodB d : ℝ) ≤ factor * width x q d := by
    rw [periodBCast, width]
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) d)]
  have he := mul_le_mul_of_nonneg_left (capacityUpper (widthPos x q hd.1).le (periodB d))
    (Nat.cast_nonneg (α := ℝ) (periodB d))
  rw [mul_add, mul_div_cancel₀ _ (by exact_mod_cast (periodBPos hd.1).ne'), mul_one] at he
  unfold widthIndex
  linarith only [hb,he]

end
end Tails
