import Tails.Height

open Polynomial

namespace Tails.Poly

variable {K : Type*} [Field K]
noncomputable section

def cubic (a b : K) : K[X] := X ^ 3 + C a * X + C b

def lead (P Q : K[X]) := (P - X * Q) ^ 2

def mid (a b : K) (P Q : K[X]) := (P + X * Q) * (P * X + C a * Q) + 2 * C b * Q ^ 2

def last (a b : K) (P Q : K[X]) := (P * X - C a * Q) ^ 2 - 4 * C b * Q * (P + X * Q)

/-- Symmetric biquadratic adjacency, without any denominators. -/
def Adj (a b : K) (P Q R S : K[X]) : Prop :=
  lead P Q * R ^ 2 - (2 * mid a b P Q) * R * S + last a b P Q * S ^ 2 = 0

variable {a b : K} {P Q R S : K[X]}

lemma Adj.symm (h : Adj a b P Q R S) : Adj a b R S P Q := by
  unfold Adj lead mid last at *
  linear_combination h

lemma Adj.reduce {G : K[X]} (h : Adj a b P Q (G * R) (G * S)) (hg : G ≠ 0) :
    Adj a b P Q R S := by
  unfold Adj at *
  apply mul_left_cancel₀ (pow_ne_zero 2 hg)
  rw [mul_zero]
  linear_combination h

lemma cubic_ne_zero (a b : K) : cubic a b ≠ 0 := by
  have h : (C a * X : K[X]).natDegree < 3 := by
    exact (natDegree_C_mul_le a X).trans_lt (by simp : (X : K[X]).natDegree < 3)
  have e : (cubic a b).natDegree = 3 := by
    rw [cubic, natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rwa [natDegree_X_pow]
  intro eq
  simp [eq] at e

lemma coeffValid (h2 : (2 : K) ≠ 0) (h : Valid P Q) (a b : K) :
    lead P Q ≠ 0 ∨ 2 * mid a b P Q ≠ 0 := by
  by_cases e : P - X * Q = 0
  · right
    have hp : P = X * Q := sub_eq_zero.mp e
    have hq : Q ≠ 0 := by
      intro hq
      rcases h with h | h <;> simp [hp, hq] at h
    rw [hp, show 2 * mid a b (X * Q) Q = C (2 : K) ^ 2 * Q ^ 2 * cubic a b by
      unfold mid cubic
      rw [map_ofNat]
      ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (C_ne_zero.mpr h2))
      (pow_ne_zero _ hq)) (cubic_ne_zero a b)
  · exact .inl (pow_ne_zero _ e)

lemma degreeBounds (a b : K) (P Q : K[X]) :
    (lead P Q).natDegree ≤ 2 * ht P Q + 2 ∧
    (2 * mid a b P Q).natDegree ≤ 2 * ht P Q + 2 ∧
    (last a b P Q).natDegree ≤ 2 * ht P Q + 2 := by
  have h1 : (P + X * Q).natDegree ≤ ht P Q + 1 := by
    apply (natDegree_add_le _ _).trans
    have := natDegree_mul_le (p := X) (q := Q)
    rw [natDegree_X] at this
    unfold ht
    omega
  have h2 : (P * X).natDegree ≤ ht P Q + 1 := by
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    exact Nat.add_le_add_right (le_max_left _ _) _
  have h3 : (C a * Q).natDegree ≤ ht P Q := (natDegree_C_mul_le _ _).trans (le_max_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · rw [lead, natDegree_pow]
    have := natDegree_mul_le (p := X) (q := Q)
    rw [natDegree_X] at this
    have := natDegree_sub_le P (X * Q)
    unfold ht
    omega
  · unfold mid
    apply natDegree_mul_le.trans
    rw [natDegree_ofNat, zero_add]
    apply (natDegree_add_le _ _).trans
    refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
    · have := natDegree_add_le (P * X) (C a * Q)
      omega
    · rw [natDegree_pow]
      have h := natDegree_mul_le (p := 2) (q := C b)
      rw [natDegree_ofNat, natDegree_C] at h
      unfold ht
      omega
  · unfold last
    apply (natDegree_sub_le _ _).trans
    refine max_le ?_ (natDegree_mul_le.trans ?_)
    · rw [natDegree_pow]
      have := natDegree_sub_le (P * X) (C a * Q)
      omega
    · have h := natDegree_mul_le (p := 4) (q := C b)
      rw [natDegree_ofNat, natDegree_C] at h
      have := natDegree_mul_le (p := 4 * C b) (q := Q)
      unfold ht at *
      omega

end
end Tails.Poly
