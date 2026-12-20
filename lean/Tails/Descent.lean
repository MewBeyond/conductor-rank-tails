import Tails.Kummer

open Polynomial

namespace Tails.Poly

variable {K : Type*} [Field K] {R S : K[X]}

lemma splitQuadratic {A B D : K[X]} (h : IsCoprime R S)
    (hl : A ≠ 0 ∨ B ≠ 0) (e : A * R ^ 2 - B * R * S + D * S ^ 2 = 0) :
    ∃ U V : K[X], Valid U V ∧ S * V = A ∧ S * U + R * V = B ∧ R * U = D := by
  obtain ⟨x, y, hxy⟩ := h
  have q : (x * R + y * S) ^ 2 = 1 := by rw [hxy, one_pow]
  let V := y ^ 2 * S * A + 2 * x * y * R * A + x ^ 2 * (B * R - D * S)
  let U := x ^ 2 * R * D + 2 * x * y * S * D + y ^ 2 * (B * S - A * R)
  have a : S * V = A := by
    unfold V
    linear_combination A * q - x ^ 2 * e
  have b : S * U + R * V = B := by
    unfold U V
    linear_combination B * q + 2 * x * y * e
  have c : R * U = D := by
    unfold U
    linear_combination D * q - y ^ 2 * e
  refine ⟨U, V, ?_, a, b, c⟩
  by_cases hu : U = 0
  · right
    intro hv
    rw [← a, ← b] at hl
    simp [hu,hv] at hl
  exact .inl hu

variable {a b : K} {P Q : K[X]}

theorem step (h2 : (2 : K) ≠ 0) (h : IsCoprime R S) (hp : Valid P Q)
    (had : Adj a b P Q R S) :
    ∃ U V : K[X], IsCoprime U V ∧ Adj a b P Q U V ∧
      ht R S + ht U V ≤ 2 * ht P Q + 2 := by
  classical
  letI := EuclideanDomain.gcdMonoid K[X]
  obtain ⟨U,V,hv,hA,hM,hC⟩ := splitQuadratic h (coeffValid h2 hp a b)
    (show lead P Q * R ^ 2 - 2 * mid a b P Q * R * S + last a b P Q * S ^ 2 = 0 from had)
  have h' : Adj a b P Q U V := by
    rw [Adj, ← hA, ← hM, ← hC]
    ring
  obtain ⟨ha,hm,hc⟩ := degreeBounds a b P Q
  rw [← hA] at ha
  rw [← hM] at hm
  rw [← hC] at hc
  have bound := factorHeight (valid_of_coprime h) hv ha hm hc
  obtain ⟨U',V',hc',hg,hu',hv',hb⟩ := factorPrimitive hv
  refine ⟨U', V', hc', ?_, by omega⟩
  apply Adj.reduce (G := gcd U V) _ hg
  rwa [← hu', ← hv']

theorem heightInequality (h2 : (2 : K) ≠ 0) (h : IsCoprime R S) (hp : IsCoprime P Q)
    (had : Adj a b P Q R S) {t : ℤ}
    (h₁ : (ht R S : ℤ) ≤ ht P Q + 1 - t) (n : ℕ) :
    0 ≤ (ht P Q : ℤ) + (n : ℤ) ^ 2 - n * t := by
  suffices ∃ A B D E : K[X], IsCoprime A B ∧ IsCoprime D E ∧ Adj a b A B D E ∧
      (ht A B : ℤ) ≤ ht P Q + (n : ℤ) ^ 2 - n * t ∧
      (ht D E : ℤ) - ht A B ≤ 2 * n + 1 - t by
    obtain ⟨_,_,_,_,_,_,_,hb,_⟩ := this
    exact (Int.natCast_nonneg _).trans hb
  induction n with
  | zero => exact ⟨P,Q,R,S,hp,h,had,by simp,by omega⟩
  | succ n ih =>
    obtain ⟨A,B,D,E,h0,h1,ha,hb,hs⟩ := ih
    obtain ⟨U,V,hu,hadj,hf⟩ := step h2 h0 (valid_of_coprime h1) ha.symm
    refine ⟨D,E,U,V,h1,hu,hadj,?_,?_⟩
    · push_cast
      linarith only [hb, hs]
    · omega

end Tails.Poly
