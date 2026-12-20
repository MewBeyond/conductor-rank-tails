import Tails.Trace
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity

open Finset

namespace Tails

noncomputable section

variable {p : ℕ}

/-- The normalized trace is defined on every residue pair. -/
def row (p : ℕ) [Fact p.Prime] (a b : ZMod p) : ℝ :=
  -(charSum a b : ℝ) / Real.sqrt p

def lam (p : ℕ) (a b : ℤ) : ℝ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    row p a b
  else 0

variable [Fact p.Prime]

theorem rowZero (hp : 2 < p) (a : ZMod p) : ∑ b : ZMod p, row p a b = 0 := by
  unfold row
  simp only [div_eq_mul_inv]
  rw [← sum_mul, sum_neg_distrib, ← Int.cast_sum, sumTrace hp, Int.cast_zero, neg_zero,
    zero_mul]

theorem rowBound (hp : 2 < p) (a b : ZMod p) : |row p a b| ≤ 2 := by
  have h : (charSum a b : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by exact_mod_cast traceSquare hp a b
  have hpr : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  rw [row, abs_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
    div_le_iff₀ (Real.sqrt_pos_of_pos hpr)]
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hpr.le]
  norm_num
  exact h

theorem lamEq (a b : ℤ) : lam p a b = row p a b := by
  rw [lam, dif_pos (Fact.out : p.Prime)]

omit [Fact p.Prime] in
lemma lamBound (hp : p.Prime) (h : 2 < p) (a b : ℤ) : |lam p a b| ≤ 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [lamEq]
  exact rowBound h _ _

def point (b : ℤ) (D t : ℕ) : ℤ := b + (D : ℤ) * t

omit [Fact p.Prime] in
theorem lamPeriodic (hp : p.Prime) (a b : ℤ) (D : ℕ) :
    Function.Periodic (fun t : ℕ => lam p a (point b D t)) p := by
  letI : Fact p.Prime := ⟨hp⟩
  intro t
  dsimp only
  rw [lamEq, lamEq]
  simp [point]

end
end Tails
