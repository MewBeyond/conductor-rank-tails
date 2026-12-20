import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset

namespace Tails

variable {L s : ℕ}

theorem largerPeriod {α : Type*} {f : ℕ → α} (h : Function.Periodic f s) (hs : s ∣ L) :
    Function.Periodic f L := by
  obtain ⟨m, rfl⟩ := hs
  simpa only [Nat.cast_id, Nat.mul_comm m s] using h.nat_mul m

theorem completeShift {α : Type*} [AddCancelCommMonoid α] {f : ℕ → α}
    (h : Function.Periodic f L) (t : ℕ) :
    ∑ i ∈ range L, f (i+t) = ∑ i ∈ range L, f i := by
  have a := sum_range_add f L t
  rw [Nat.add_comm L t, sum_range_add f t L] at a
  have b : ∑ i ∈ range t, f (L+i) = ∑ i ∈ range t, f i :=
    sum_congr rfl fun i _ => by rw [Nat.add_comm L, h i]
  rw [b, add_comm] at a
  simpa only [Nat.add_comm t] using add_right_cancel a

noncomputable section

def mean (L : ℕ) (f : ℕ → ℝ) : ℝ := (∑ i ∈ range L, f i) / L

lemma meanShift {f : ℕ → ℝ} (h : Function.Periodic f L) (t : ℕ) :
    mean L (fun i => f (i+t)) = mean L f := by rw [mean, mean, completeShift h]

lemma meanConst (h : 0 < L) (c : ℝ) : mean L (fun _ => c) = c := by
  rw [mean, sum_const, card_range, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀]
  exact_mod_cast h.ne'

lemma meanAdd (f g : ℕ → ℝ) :
    mean L (fun i => f i + g i) = mean L f + mean L g := by
  rw [mean, mean, mean, sum_add_distrib, add_div]

lemma meanScale (c : ℝ) (f : ℕ → ℝ) :
    mean L (fun i => c * f i) = c * mean L f := by
  rw [mean, mean, ← mul_sum, mul_div_assoc]

lemma meanMono {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) :
    mean L f ≤ mean L g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

lemma meanNonneg {f : ℕ → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ mean L f :=
  div_nonneg (sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

lemma meanSum {α : Type*} (u : Finset α) (f : α → ℕ → ℝ) :
    mean L (fun i => ∑ j ∈ u, f j i) = ∑ j ∈ u, mean L (f j) := by
  simp only [mean, div_eq_mul_inv, sum_mul]
  rw [sum_comm]

end
end Tails
