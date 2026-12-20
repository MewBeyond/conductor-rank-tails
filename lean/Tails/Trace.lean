import Tails.Roots

open Polynomial Finset

namespace Tails

variable {p : ℕ} [Fact p.Prime]

lemma primeGap (hp : 2 < p) (m : ℕ) : (p : ℤ) ≠ (m : ℤ) * (m + 1) := by
  intro h
  have h' : p = m * (m + 1) := by exact_mod_cast h
  have hdiv : m ∣ p := ⟨m+1,h'⟩
  rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd m hdiv with he | he
  · rw [he] at h'
    omega
  · rw [he] at h'
    nlinarith

lemma integerBound (hp : 2 < p) {s : ℤ}
    (h : ∀ n : ℕ, 0 ≤ (p : ℤ) + (n : ℤ) ^ 2 - n * (s.natAbs : ℤ)) :
    s ^ 2 ≤ 4 * (p : ℤ) := by
  let m := s.natAbs / 2
  have hm := h m
  rw [← Int.natAbs_sq]
  have hcase : (s.natAbs : ℤ) = 2 * m ∨ (s.natAbs : ℤ) = 2 * m + 1 := by
    unfold m
    omega
  rcases hcase with h' | h' <;> rw [h'] at hm ⊢
  · linarith only [hm]
  · have le : (m : ℤ) * (m + 1) ≤ p := by linarith only [hm]
    have lt := lt_of_le_of_ne le (Ne.symm (primeGap hp m))
    linarith only [Int.add_one_le_of_lt lt]

/-- Hasse's bound for the unnormalized sum, valid even for a singular cubic. -/
theorem traceSquare (hp : 2 < p) (a b : ZMod p) :
    charSum a b ^ 2 ≤ 4 * (p : ℤ) := by
  apply integerBound hp
  obtain ⟨e, he, heq⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e * charSum a b = (charSum a b).natAbs := by
    rcases le_total 0 (charSum a b) with h | h
    · exact ⟨1, .inl rfl, by rw [one_mul]; omega⟩
    · exact ⟨-1, .inr rfl, by rw [neg_one_mul]; omega⟩
  obtain ⟨R,S,hc,ha,hb⟩ := Poly.startHeight a b hp he
  have h0 : Poly.ht ((X : (ZMod p)[X]) ^ p) 1 = p := by
    simp [Poly.ht]
  rw [heq] at hb
  intro n
  have h := Poly.heightInequality (twoNeZero hp) hc isCoprime_one_right ha
    (t := (charSum a b).natAbs) (by rwa [h0]) n
  rwa [h0] at h

theorem shiftedMean (hp : 2 < p) (u : ZMod p) :
    ∑ b : ZMod p, quadraticChar (ZMod p) (u + b) = 0 :=
  (Equiv.sum_comp (Equiv.addLeft u) (quadraticChar (ZMod p))).trans
    (quadraticChar_sum_zero (charNeTwo hp))

theorem sumTrace (hp : 2 < p) (a : ZMod p) :
    ∑ b : ZMod p, charSum a b = 0 := by
  unfold charSum
  rw [sum_comm]
  exact sum_eq_zero (fun x _ => shiftedMean hp (x ^ 3 + a * x))

/-- Both a node and a cusp are covered by the factorization at a repeated root. -/
theorem repeatedRoot (hp : 2 < p) (u : ZMod p) :
    charSum (-3 * u ^ 2) (2 * u ^ 3) = -quadraticChar (ZMod p) (3 * u) := by
  have ht : ∑ x : ZMod p, quadraticChar (ZMod p) (x + 2 * u) = 0 :=
    (Equiv.sum_comp (Equiv.addRight (2 * u)) (quadraticChar (ZMod p))).trans
      (quadraticChar_sum_zero (charNeTwo hp))
  have heq : charSum (-3 * u ^ 2) (2 * u ^ 3) +
      (∑ x : ZMod p, if x = u then quadraticChar (ZMod p) (3 * u) else 0) =
      ∑ x : ZMod p, quadraticChar (ZMod p) (x + 2 * u) := by
    unfold charSum
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [show x ^ 3 + -3 * u ^ 2 * x + 2 * u ^ 3 = (x-u)^2 * (x+2*u) by ring]
    by_cases e : x = u
    · rw [e, if_pos rfl, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul,
        quadraticChar_zero, zero_add, show u + 2 * u = 3 * u by ring]
    · rw [if_neg e, add_zero, map_mul, quadraticChar_sq_one' (sub_ne_zero.mpr e), one_mul]
  rw [ht, sum_ite_eq', if_pos (mem_univ u)] at heq
  exact eq_neg_of_add_eq_zero_left heq


theorem singularTrace (hp : 3 < p) {a b : ZMod p} (h : 4 * a ^ 3 + 27 * b ^ 2 = 0) :
    ∃ u : ZMod p, a = -3 * u ^ 2 ∧ b = 2 * u ^ 3 ∧
      charSum a b = -quadraticChar (ZMod p) (3 * u) := by
  have h₂ := twoNeZero (show 2 < p by omega)
  have h₃ : (3 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  suffices ∃ u : ZMod p, a = -3 * u ^ 2 ∧ b = 2 * u ^ 3 by
    obtain ⟨u,hu,hv⟩ := this
    exact ⟨u,hu,hv,by rw [hu,hv]; exact repeatedRoot (by omega) u⟩
  by_cases ha : a = 0
  · have hn : (27 : ZMod p) ≠ 0 := by
      rw [show (27 : ZMod p) = 3 ^ 3 by ring]
      exact pow_ne_zero _ h₃
    rw [ha, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_add] at h
    have hb := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ((mul_eq_zero.mp h).resolve_left hn)
    exact ⟨0, by simp [ha], by simp [hb]⟩
  let u := -3 * b / (2 * a)
  have he : 2 * a * u = -3 * b := mul_div_cancel₀ _ (mul_ne_zero h₂ ha)
  have hu : a = -3 * u ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero h₂ ha))
    linear_combination h + 3 * (2 * a * u - 3 * b) * he
  refine ⟨u, hu, ?_⟩
  apply mul_left_cancel₀ h₃
  linear_combination he - 2 * u * hu

end Tails
