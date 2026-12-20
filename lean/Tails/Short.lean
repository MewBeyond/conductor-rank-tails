import Tails.Score
import Tails.CRT
import Tails.Transfer

open Finset

namespace Tails

variable {J D k : ℕ} {z : ℝ}

/-- A common length accommodates even the products with repeated factors. -/
lemma commonLength (_hj : 0 < J) (hz : 2 ≤ z) (D : ℕ) :
    ∃ L : ℕ, 32 * J ≤ L ∧ J.factorial ∣ L ∧ (∏ p ∈ primes z D, p) ∣ L := by
  let P := ∏ p ∈ primes z D, p
  have hp : 0 < P := prod_pos fun p h => (primeInfo hz h).1.pos
  refine ⟨32 * J * J.factorial * P, ?_, (dvd_mul_left _ _).trans (dvd_mul_right _ _),
    dvd_mul_left _ _⟩
  exact (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)).trans (Nat.le_mul_of_pos_right _ hp)

noncomputable def shortConstant : ℝ := 12 * momentConstant

lemma shortConstantPos : 0 < shortConstant := mul_pos (by norm_num) momentConstantPos

theorem shortMoment (hj : 0 < J) (hz : 2 ≤ z) (hk : z ^ (2*k) ≤ J)
    (A B : ℤ) (D : ℕ) (I : Finset ℕ) (hi : ∀ t ∈ I, t ≤ J) :
    ∑ t ∈ I, score z D A (point B D t) ^ (2*k) ≤
      32 * J * (shortConstant * k * Real.log z ^ 2) ^ k := by
  obtain ⟨L,hL,hd,hprod⟩ := commonLength hj hz D
  have hL0 : 0 < L := by omega
  let Y := fun p t => lam p A (point B D t)
  have hpr : ∀ p ∈ primes z D, Nat.Prime p ∧ ¬p ∣ D := fun p h =>
    ⟨(primeInfo hz h).1, (primeInfo hz h).2.2.1⟩
  have hind : Independent L (primes z D) Y :=
    crtIndependent A B hL0 (primes z D) hpr hprod
  have hzero (p : ℕ) (h : p ∈ primes z D) : mean L (Y p) = 0 := by
    obtain ⟨hp,hg,hnd,_⟩ := primeInfo hz h
    letI : Fact p.Prime := ⟨hp⟩
    exact progressionZero (by omega) hnd
      ((dvd_prod_of_mem (fun q => q) h).trans hprod) A B
  have bound (p : ℕ) (h : p ∈ primes z D) (i : ℕ) : |Y p i| ≤ 2 := by
    obtain ⟨hp,hg,_⟩ := primeInfo hz h
    exact lamBound hp (by omega) _ _
  let F := fun p t => coeff z p * Y p t
  have hF (p) (h : p ∈ primes z D) : Function.Periodic (F p) p := by
    intro i
    exact congrArg (fun r => coeff z p * r) (lamPeriodic (hpr p h).1 A B D i)
  have hS (p) (h : p ∈ primes z D) : 0 < p ∧ (p : ℝ) ≤ z :=
    ⟨(hpr p h).1.pos,(primeInfo hz h).2.2.2⟩
  refine (transfer hj hL hd (by linarith : 0 ≤ z) hS hF hk I hi).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (moment hL0 hind hzero bound (coeff z) k).trans ?_
  have hc := momentConstantPos
  apply pow_le_pow_left₀ (by positivity)
  exact (mul_le_mul_of_nonneg_left (variance hz D)
    (by positivity : 0 ≤ momentConstant * k)).trans_eq (by unfold shortConstant; ring)

/-- Integer progression, with no assumption on the sign of the endpoints.
The empty set and a progression consisting of a single point are permitted. -/
theorem shortInterval (hj : 0 < J) (hz : 2 ≤ z) (hk : z ^ (2*k) ≤ J)
    (A B : ℤ) (D : ℕ) (I : Finset ℤ)
    (hi : ∀ s ∈ I, ∀ t ∈ I, t - s ≤ (J : ℤ)) :
    ∑ t ∈ I, score z D A (B + D * t) ^ (2*k) ≤
      32 * J * (shortConstant * k * Real.log z ^ 2) ^ k := by
  rcases I.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]
    have := shortConstantPos
    positivity
  let a := I.min' h
  let f (t : ℤ) := (t-a).toNat
  have ha : a ∈ I := min'_mem I h
  have hf (t) (ht : t ∈ I) : (f t : ℤ) = t-a :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (min'_le I t ht))
  have hm : ∀ j ∈ I.image f, j ≤ J := by
    intro j hj'
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj'
    exact Int.ofNat_le.mp ((hf t ht).trans_le (hi a ha t ht))
  have hin : Set.InjOn f I := by
    intro s hs t ht he
    have h₁ := hf s hs
    have h₂ := hf t ht
    omega
  refine le_trans (le_of_eq ?_) (shortMoment hj hz hk A (B + D*a) D (I.image f) hm)
  rw [sum_image hin]
  refine sum_congr rfl fun t ht => ?_
  rw [point, hf t ht]
  ring_nf

end Tails
