import Tails.Line

open Real Finset

namespace Tails

noncomputable section

def sizeFactor (x : ℝ) := exp (5*x/6)
def rate (a : ℝ) (R : ℕ) := exp (-a * entropy R)
def event (P : Model → ℝ) (r : Rank) (x : ℝ) (R : ℕ) (e : Model) : Prop :=
  Good e ∧ P e < exp x ∧ R ≤ r e

def Uniform (P : Model → ℝ) (r : Rank) (a : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, log 3 ≤ x → ∀ R : ℕ,
    Count (event P r x R) (K * sizeFactor x * rate a R)

lemma sizeFactorPos (x : ℝ) : 0 < sizeFactor x := exp_pos _
lemma ratePos (a : ℝ) (R : ℕ) : 0 < rate a R := exp_pos _
lemma rateMono {a b : ℝ} (h : a ≤ b) (R : ℕ) : rate b R ≤ rate a R :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (entropyNonneg R))

variable {x : ℝ} {e : Model} {J : ℕ}

lemma expTwo (x : ℝ) : exp (x/2) ^ 2 = exp x := by
  rw [← Real.exp_nat_mul]
  push_cast
  ring_nf

lemma expThree (x : ℝ) : exp (x/3) ^ 3 = exp x := by
  rw [← Real.exp_nat_mul]
  push_cast
  ring_nf

lemma heightA (h : height e ≤ exp x) : |(e.1 : ℝ)| ≤ exp (x/3) := by
  have h₁ : 4 * |(e.1 : ℝ)| ^ 3 ≤ exp x := (le_max_left _ _).trans h
  by_contra! hh
  have h₂ := pow_lt_pow_left₀ hh (exp_pos _).le (by decide : 3 ≠ 0)
  rw [expThree] at h₂
  linarith only [h₁,h₂,exp_pos x]

lemma heightB (h : height e ≤ exp x) : |(e.2 : ℝ)| ≤ exp (x/2) / 2 := by
  have h₁ : 27 * (e.2 : ℝ) ^ 2 ≤ exp x := (le_max_right _ _).trans h
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [div_pow, expTwo]
  linarith only [h₁,exp_pos x]

lemma heightSpan {f : Model} (he : height e ≤ exp x) (hf : height f ≤ exp x) :
    (f.2 : ℝ) - e.2 ≤ exp (x/2) := by
  linarith only [(abs_le.mp (heightB he)).1, (abs_le.mp (heightB hf)).2]

lemma expHalfOne (hx : 0 ≤ x) : 1 ≤ exp (x/2) := one_le_exp_iff.mpr (by positivity)

lemma logIndexUpper (hx : log 3 ≤ x) (hJ : 0 < J) (hb : (J : ℝ) ≤ 2 * exp (x/2)) :
    log J ≤ 2*x := by
  have h := Real.log_le_log (by positivity) hb
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at h
  have := Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ≤ 3)
  linarith [xPos hx]

lemma heightCountBox (hx : 0 ≤ x) :
    Count (fun e => height e ≤ exp x) (9 * sizeFactor x) := by
  have ha := (windowBound (one_le_exp_iff.mpr (by positivity : 0 ≤ x/3)))
  have hb := windowBound (expHalfOne hx)
  intro s hs
  have hsub : s ⊆ (window (exp (x/3))) ×ˢ (window (exp (x/2))) := by
    intro e he
    have h := hs e he
    exact mem_product.mpr ⟨windowMem (heightA h), windowMem
      ((heightB h).trans (by linarith [exp_pos (x/2)]))⟩
  apply le_trans (Nat.cast_le.mpr (card_le_card hsub))
  rw [card_product, Nat.cast_mul]
  refine (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← exp_add, sizeFactor]
  ring_nf

end
end Tails
