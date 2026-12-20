import Tails.Descent
import Mathlib.NumberTheory.LegendreSymbol.Basic

open Polynomial Finset

namespace Tails

variable {p : ℕ} [Fact p.Prime]

def charSum (a b : ZMod p) : ℤ :=
  ∑ c : ZMod p, quadraticChar (ZMod p) (c ^ 3 + a * c + b)

lemma charNeTwo (h : 2 < p) : ringChar (ZMod p) ≠ 2 := by
  rw [ringChar.eq (ZMod p) p]
  omega

lemma twoNeZero (h : 2 < p) : (2 : ZMod p) ≠ 0 := by
  simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) h)

namespace Poly
noncomputable section

def den (p : ℕ) : (ZMod p)[X] := (X ^ p - X) ^ 2
def num (a b : ZMod p) (e : ℤ) : (ZMod p)[X] :=
  mid a b (X ^ p) 1 - 2 * C (e : ZMod p) * cubic a b ^ (p / 2 + 1)

variable (a b : ZMod p)

lemma frobCubic :
    (X ^ p) ^ 3 + C a * X ^ p + C b = cubic a b ^ p := by
  rw [cubic, add_pow_char, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card,
    ZMod.pow_card]
  ring

lemma denDegree (hp : 2 < p) : (den p).natDegree = 2 * p := by
  rw [den, natDegree_pow, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X, natDegree_X_pow]
  omega

lemma denNe (hp : 2 < p) : den p ≠ 0 := by
  intro h
  have hh := denDegree hp
  rw [h, natDegree_zero] at hh
  omega

lemma numHeight (hp : 2 < p) (e : ℤ) : ht (num a b e) (den p) ≤ 2 * p + 1 := by
  unfold ht
  rw [denDegree hp]
  refine max_le ?_ (by omega)
  unfold num
  apply (natDegree_sub_le _ _).trans
  refine max_le ?_ (natDegree_mul_le.trans ?_)
  · unfold mid
    simp only [mul_one, one_pow]
    apply (natDegree_add_le _ _).trans
    refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
    · rw [natDegree_add_C]
      have h := natDegree_add_le (X ^ p : (ZMod p)[X]) X
      have h' := natDegree_mul_le (p := (X : (ZMod p)[X]) ^ p) (q := X)
      rw [natDegree_X, natDegree_X_pow] at h h'
      omega
    · rw [natDegree_ofNat, natDegree_C]
      omega
  · have hc : (cubic a b).natDegree ≤ 3 := by
      rw [cubic, natDegree_add_C]
      apply (natDegree_add_le _ _).trans
      rw [natDegree_X_pow]
      exact max_le le_rfl ((natDegree_C_mul_le a X).trans (by simp))
    have h := natDegree_mul_le (p := 2) (q := C (e : ZMod p))
    rw [natDegree_ofNat, natDegree_C] at h
    rw [natDegree_pow]
    have := Nat.mul_le_mul_left (p / 2 + 1) hc
    omega

lemma discriminantIdentity {K : Type*} [Field K] (a b : K) (P : K[X]) :
    mid a b P 1 ^ 2 - lead P 1 * last a b P 1 = 4 * cubic a b * (P ^ 3 + C a * P + C b) := by
  unfold mid lead last cubic
  ring

lemma numProd (hp : 2 < p) {e : ℤ} (he : e = 1 ∨ e = -1) :
    num a b e * num a b (-e) = den p * last a b (X ^ p) 1 := by
  have hp' := Fact.out (p := p.Prime)
  obtain ⟨k,hk⟩ := hp'.odd_of_ne_two (by omega)
  have hpow : (cubic a b ^ (p / 2 + 1)) ^ 2 = cubic a b * cubic a b ^ p := by
    rw [← pow_mul, show (p / 2 + 1) * 2 = p + 1 by omega, pow_succ, mul_comm]
  have eq := discriminantIdentity a b (X ^ p)
  rw [frobCubic] at eq
  have ed : lead (X ^ p) 1 = den p := by rw [lead, mul_one, den]
  rw [ed] at eq
  rcases he with rfl | rfl <;>
    simp only [num, Int.cast_neg, Int.cast_one, map_neg, map_one] <;>
    linear_combination eq - 4 * hpow

lemma numAdj (hp : 2 < p) {e : ℤ} (he : e = 1 ∨ e = -1) :
    Adj a b (X ^ p) 1 (num a b e) (den p) := by
  have eq : num a b e + num a b (-e) = 2 * mid a b (X ^ p) 1 := by
    rw [num, num, Int.cast_neg, map_neg]
    ring
  rw [Adj, show lead (X ^ p) 1 = den p by rw [lead, mul_one, den], ← eq]
  linear_combination -den p * numProd a b hp he

lemma numEval (hp : 2 < p) (e : ℤ) (c : ZMod p) :
    eval c (num a b e) = 2 * (c ^ 3 + a * c + b) *
      (1 - (e : ZMod p) * (quadraticChar (ZMod p) (c ^ 3 + a * c + b) : ZMod p)) := by
  rw [quadraticChar_eq_pow_of_char_ne_two' (charNeTwo hp), ZMod.card]
  simp only [num, mid, cubic, eval_sub, eval_mul, eval_add, eval_C, eval_X,
    eval_ofNat, eval_one, eval_pow, ZMod.pow_card, pow_succ (c ^ 3 + a * c + b) (p / 2)]
  ring

end
end Poly
end Tails
