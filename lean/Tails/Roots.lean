import Tails.Frobenius

open Polynomial Finset

namespace Tails.Poly

variable {p : ℕ} [Fact p.Prime] (a b : ZMod p)

def mult (e : ℤ) (c : ZMod p) : ℕ :=
  (1 + e * quadraticChar (ZMod p) (c ^ 3 + a * c + b)).toNat

lemma multDegree {e : ℤ} (he : e = 1 ∨ e = -1) :
    (↑(∏ c : ZMod p, (X - C c) ^ mult a b e c).natDegree : ℤ) = p + e * charSum a b := by
  rw [natDegree_prod_of_monic _ _ (fun c _ => (monic_X_sub_C c).pow _), Nat.cast_sum]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, mult]
  have heq : ∀ c : ZMod p, 0 ≤ 1 + e * quadraticChar (ZMod p) (c ^ 3 + a * c + b) := by
    intro c
    by_cases h : c ^ 3 + a * c + b = 0
    · simp [h]
    rcases quadraticChar_dichotomy h with h' | h' <;> rcases he with rfl | rfl <;>
      rw [h'] <;> decide
  simp_rw [Int.toNat_of_nonneg (heq _)]
  rw [sum_add_distrib, ← mul_sum]
  simp [charSum, ZMod.card]

lemma multDvd (hp : 2 < p) {e : ℤ} (he : e = 1 ∨ e = -1) (c : ZMod p) :
    (X - C c) ^ mult a b e c ∣ num a b e ∧
      (X - C c) ^ mult a b e c ∣ den p := by
  have hd : X - C c ∣ (X ^ p - X) := by
    rw [dvd_iff_isRoot, IsRoot.def]
    simp [ZMod.pow_card]
  by_cases h : c ^ 3 + a * c + b = 0
  · simp only [mult, h, quadraticChar_zero, mul_zero, add_zero, Int.toNat_one, pow_one]
    refine ⟨?_, hd.trans (dvd_pow_self _ (by decide : 2 ≠ 0))⟩
    rw [dvd_iff_isRoot, IsRoot.def, numEval a b hp, h]
    ring
  have hc : e * quadraticChar (ZMod p) (c ^ 3 + a * c + b) = 1 ∨
      e * quadraticChar (ZMod p) (c ^ 3 + a * c + b) = -1 := by
    rcases quadraticChar_dichotomy h with h' | h' <;> rcases he with rfl | rfl <;>
      rw [h'] <;> decide
  rcases hc with hh | hh
  · rw [mult, hh, show (1 + 1 : ℤ).toNat = 2 from rfl]
    have hh' := congrArg (Int.cast (R := ZMod p)) hh
    rw [Int.cast_mul, Int.cast_one] at hh'
    have hn : ¬ X - C c ∣ num a b (-e) := by
      rw [dvd_iff_isRoot, IsRoot.def, numEval a b hp, Int.cast_neg, neg_mul, hh',
        sub_neg_eq_add, one_add_one_eq_two]
      exact mul_ne_zero (mul_ne_zero (twoNeZero hp) h) (twoNeZero hp)
    have hpow : (X - C c) ^ 2 ∣ den p := pow_dvd_pow_of_dvd hd _
    refine ⟨?_, hpow⟩
    apply ((irreducible_X_sub_C c).coprime_iff_not_dvd.mpr hn).pow_left.dvd_of_dvd_mul_right
    rw [numProd a b hp he]
    exact dvd_mul_of_dvd_left hpow _
  · rw [mult, hh, show (1 + -1 : ℤ).toNat = 0 from rfl, pow_zero]
    exact ⟨one_dvd _, one_dvd _⟩

theorem startHeight (hp : 2 < p) {e : ℤ} (he : e = 1 ∨ e = -1) :
    ∃ R S : (ZMod p)[X], IsCoprime R S ∧ Adj a b (X ^ p) 1 R S ∧
      (ht R S : ℤ) ≤ (p : ℤ) + 1 - e * charSum a b := by
  letI := EuclideanDomain.gcdMonoid (ZMod p)[X]
  have valid : Valid (num a b e) (den p) := .inr (denNe hp)
  obtain ⟨R,S,hc,hg,hr,hs,hb⟩ := factorPrimitive valid
  refine ⟨R,S,hc,?_,?_⟩
  · apply Adj.reduce (G := gcd (num a b e) (den p)) _ hg
    rw [← hr, ← hs]
    exact numAdj a b hp he
  · have hprod : (∏ c : ZMod p, (X - C c) ^ mult a b e c) ∣ gcd (num a b e) (den p) := by
      apply Finset.prod_dvd_of_coprime
      · intro c _ d _ hne
        exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow
      · intro c _
        exact dvd_gcd (multDvd a b hp he c).1 (multDvd a b hp he c).2
    have hdeg := natDegree_le_of_dvd hprod hg
    have hmul := multDegree a b he
    have hupper := numHeight a b hp e
    omega

end Tails.Poly
