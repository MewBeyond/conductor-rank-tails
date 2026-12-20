import Tails.Budget

open Finset Real

namespace Tails

noncomputable section

def active (q : ℝ) := Finset.Icc 1 ⌊64*exp q⌋₊

lemma memActive {q : ℝ} {d : ℕ} : d ∈ active q ↔ Within q d := by
  rw [active, mem_Icc, Nat.le_floor_iff (by positivity)]
  exact Iff.rfl

variable {q x η K : ℝ} {V : Cover} {N : Conductor} {r : Rank}

lemma densityWeighted (hη : 0 < η) (h : DensitySum V η K) (q : ℝ) :
    ∑ d ∈ active q, d * density V d ≤
      exp (η*log 64) * exp (η*q) * K := by
  have hh (d) (hd : d ∈ active q) : (d : ℝ) ≤
      exp (η*log 64) * exp (η*q) * (d : ℝ) ^ (1-η) := by
    have hw := memActive.mp hd
    have h0 : 0 < (d : ℝ) := by exact_mod_cast hw.1
    have h₁ := log_le_log h0 hw.2
    rw [log_mul (by norm_num) (exp_pos q).ne', log_exp] at h₁
    rw [Real.rpow_def_of_pos h0, ← exp_add, ← exp_add, ← log_le_iff_le_exp h0]
    linarith only [mul_le_mul_of_nonneg_left h₁ hη.le]
  calc
    _ ≤ exp (η*log 64) * exp (η*q) * ∑ d ∈ active q, (d : ℝ) ^ (1-η) * density V d := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hh d hd) (densityNonneg V d)
    _ ≤ _ := mul_le_mul_of_nonneg_left (h _ (fun _ hd => (memActive.mp hd).1)) (by positivity)

def saving (η : ℝ) := 1/18 - 2*η

def mixedRate (η x : ℝ) (R : ℕ) := rate (1/4-η) R + exp (-saving η*x)

lemma mixedPos (η x : ℝ) (R : ℕ) : 0 < mixedRate η x R :=
  add_pos (ratePos _ _) (exp_pos _)

lemma expConvexPair {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (a b : ℝ) :
    exp ((1-t)*a + t*b) ≤ exp a + exp b := by
  rcases le_total a b with h | h
  · refine le_trans (b := exp b) (exp_le_exp.mpr ?_) (le_add_of_nonneg_left (exp_pos _).le)
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht')]
  · refine le_trans (b := exp a) (exp_le_exp.mpr ?_) (le_add_of_nonneg_right (exp_pos _).le)
    linarith only [mul_le_mul_of_nonneg_left h ht]

/-- The two ends of the exponent after reserving a summable strip factor. -/
theorem endpoints (hx : 0 < x) (hη : 0 < η) (hq : 0 ≤ q) (hu : 3*q ≤ x) (R : ℕ) :
    exp (-q/6) * stepRate η x q R * exp (η*q) ≤
      exp (-η*q) * mixedRate η x R := by
  let t := 3*(q/x)
  let a := -(1/4-η) * entropy R
  let b := -saving η*x
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := sub_nonneg.mp (stripFraction hx hq hu).1
  apply le_trans _ (mul_le_mul_of_nonneg_left (expConvexPair ht ht' a b) (exp_pos (-η*q)).le)
  rw [stepRate, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  have htq : t*x = 3*q := by unfold t; field_simp
  unfold b saving a
  change -q/6 + (-(1-t) * (1/4-η) * entropy R + 3*η*q) + η*q ≤ _
  linarith only [htq, congrArg (fun y => y*η) htq, mul_nonneg hη.le hq]

end
end Tails
