import Tails.Rows
import Tails.PrimeSums

open Finset Real

namespace Tails

noncomputable section

def primes (z : ℝ) (D : ℕ) : Finset ℕ :=
  (range (⌊z⌋₊ + 1)).filter fun p => p.Prime ∧ 100 < p ∧ ¬p ∣ D

def coeff (z : ℝ) (p : ℕ) : ℝ := log p / √p * (1 - log p / log z)

def score (z : ℝ) (D : ℕ) (A B : ℤ) : ℝ :=
  ∑ p ∈ primes z D, coeff z p * lam p A B

variable {z : ℝ} {D p : ℕ}

lemma primeInfo (hz : 2 ≤ z) (h : p ∈ primes z D) :
    p.Prime ∧ 100 < p ∧ ¬p ∣ D ∧ (p : ℝ) ≤ z := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_filter.mp h
  have h₅ := Nat.lt_succ.mp (mem_range.mp h₁)
  exact ⟨h₂,h₃,h₄,(Nat.cast_le.mpr h₅).trans (Nat.floor_le (by linarith))⟩

theorem coeffBound (hz : 2 ≤ z) (h : p ∈ primes z D) :
    0 ≤ coeff z p ∧ coeff z p ≤ log p / √p := by
  obtain ⟨hpr,_,_,hp⟩ := primeInfo hz h
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
  have hl := Real.log_pos (by linarith : 1 < z)
  have h₀ := div_nonneg (logPrime hpr) (sqrt_nonneg p)
  exact ⟨mul_nonneg h₀ (sub_nonneg.mpr ((div_le_one hl).mpr (log_le_log hp0 hp))),
    mul_le_of_le_one_right h₀ (sub_le_self _ (div_nonneg (logPrime hpr) hl.le))⟩

theorem variance (hz : 2 ≤ z) (D : ℕ) :
    ∑ p ∈ primes z D, coeff z p ^ 2 ≤ 12 * log z ^ 2 := by
  have hsum := (primeSums (S := primes z D) (by linarith : 1 ≤ z) fun p h =>
    ⟨(primeInfo hz h).1, (primeInfo hz h).2.2.2⟩).1
  calc
    _ ≤ ∑ p ∈ primes z D, log z * (log p / p) := by
      refine sum_le_sum fun p h => ?_
      obtain ⟨hpr,_,_,hp⟩ := primeInfo hz h
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
      obtain ⟨h₀,h₁⟩ := coeffBound hz h
      apply (pow_le_pow_left₀ h₀ h₁ 2).trans
      rw [div_pow, sq_sqrt hp0.le, sq, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (log_le_log hp0 hp) (logPrime hpr)) hp0.le
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum (log_nonneg (by linarith))).trans_eq (by ring)

lemma filterPrimes (z : ℝ) (D : ℕ) :
    (primes z 1).filter (fun p => ¬p ∣ D) = primes z D := by
  ext p
  simp only [primes, mem_filter]
  constructor
  · exact fun ⟨⟨hr,hp,hg,_⟩,hd⟩ => ⟨hr,hp,hg,hd⟩
  · exact fun ⟨hr,hp,hg,hd⟩ => ⟨⟨hr,hp,hg,hp.not_dvd_one⟩,hd⟩

theorem omitted (hz : 2 ≤ z) (hD : 0 < D) (A B : ℤ) :
    |score z 1 A B - score z D A B| ≤ 50 * √(1 + log D) := by
  unfold score
  let S := (primes z 1).filter (fun p : ℕ => p ∣ D)
  have e := sum_filter_add_sum_filter_not (primes z 1) (fun p => p ∣ D)
    (fun p => coeff z p * lam p A B)
  rw [filterPrimes] at e
  rw [← e, add_sub_cancel_right]
  have hd := divisorSum (S := S) hD (fun p h =>
    ⟨(primeInfo hz (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩)
  calc
    _ ≤ ∑ p ∈ S, |coeff z p * lam p A B| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, (log p / √p) * 2 := by
      refine sum_le_sum fun p h => ?_
      have h' := (mem_filter.mp h).1
      obtain ⟨hpr,hg,_⟩ := primeInfo hz h'
      obtain ⟨hc,hc'⟩ := coeffBound hz h'
      rw [abs_mul, abs_of_nonneg hc]
      exact mul_le_mul hc' (lamBound hpr (by omega) A B) (abs_nonneg _) (hc.trans hc')
    _ ≤ _ := by rw [← sum_mul]; linarith only [hd]

end
end Tails
