import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial

namespace Tails.Poly

variable {K : Type*} [Field K]

/-- Height of a pair of coordinate polynomials, including a point at infinity. -/
def ht (P Q : K[X]) : ℕ := max P.natDegree Q.natDegree

def Valid (P Q : K[X]) : Prop := P ≠ 0 ∨ Q ≠ 0

lemma valid_of_coprime {P Q : K[X]} (h : IsCoprime P Q) : Valid P Q := by
  obtain ⟨x,y,hxy⟩ := h
  by_cases hP : P = 0
  · right
    intro hQ
    simp [hP, hQ] at hxy
  · exact Or.inl hP

lemma takeMax {P Q : K[X]} (h : Valid P Q) :
    (P ≠ 0 ∧ ht P Q = P.natDegree) ∨ (Q ≠ 0 ∧ ht P Q = Q.natDegree) := by
  by_cases hP : P = 0
  · exact .inr ⟨h.resolve_left (not_not.mpr hP), by simp [ht, hP]⟩
  by_cases hQ : Q = 0
  · exact .inl ⟨hP, by simp [ht, hQ]⟩
  rcases le_total P.natDegree Q.natDegree with h' | h'
  · exact .inr ⟨hQ, max_eq_right h'⟩
  · exact .inl ⟨hP, max_eq_left h'⟩

theorem factorPrimitive [GCDMonoid K[X]] {P Q : K[X]} (h : Valid P Q) :
    ∃ R S : K[X], IsCoprime R S ∧ gcd P Q ≠ 0 ∧
      P = gcd P Q * R ∧ Q = gcd P Q * S ∧
      (gcd P Q).natDegree + ht R S ≤ ht P Q := by
  have hn : gcd P Q ≠ 0 := h.elim gcd_ne_zero_of_left gcd_ne_zero_of_right
  let R := P / gcd P Q
  let S := Q / gcd P Q
  have hc : IsCoprime R S := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hn
  have hP : P = gcd P Q * R := (EuclideanDomain.mul_div_cancel' hn (gcd_dvd_left P Q)).symm
  have hQ : Q = gcd P Q * S := (EuclideanDomain.mul_div_cancel' hn (gcd_dvd_right P Q)).symm
  refine ⟨R, S, hc, hn, hP, hQ, ?_⟩
  rcases takeMax (valid_of_coprime hc) with ⟨hR, e⟩ | ⟨hS, e⟩
  · rw [e, ← natDegree_mul hn hR, ← hP]
    exact le_max_left _ _
  · rw [e, ← natDegree_mul hn hS, ← hQ]
    exact le_max_right _ _

lemma cross {A M B Z : K[X]} {n : ℕ}
    (ha : A.natDegree ≤ n) (hm : M.natDegree ≤ n) (hb : B.natDegree ≤ n)
    (hz : Z ^ 2 = M * Z - A * B) : Z.natDegree ≤ n := by
  have aux := natDegree_sub_le (M * Z) (A * B)
  rw [← hz, natDegree_pow] at aux
  have h₁ := natDegree_mul_le (p := M) (q := Z)
  have h₂ := natDegree_mul_le (p := A) (q := B)
  omega

theorem factorHeight {R S U V : K[X]} {n : ℕ}
    (h : Valid R S) (h' : Valid U V) (ha : (S * V).natDegree ≤ n)
    (hm : (S * U + R * V).natDegree ≤ n) (hb : (R * U).natDegree ≤ n) :
    ht R S + ht U V ≤ n := by
  have h₁ : (S * U).natDegree ≤ n := cross ha hm hb (by ring)
  have h₂ : (R * V).natDegree ≤ n := cross ha hm hb (by ring)
  rcases takeMax h with ⟨hx, he⟩ | ⟨hx, he⟩ <;>
    rcases takeMax h' with ⟨hy, hf⟩ | ⟨hy, hf⟩ <;>
    rw [he, hf, ← natDegree_mul hx hy] <;> assumption

end Tails.Poly
