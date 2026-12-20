import Tails.HeightOrder

open Real

namespace Tails

def family (P : Model → ℝ) (X : ℝ) : Set Model := {e | Good e ∧ P e < X}

def upperSet (P : Model → ℝ) (r : Rank) (X : ℝ) (R : ℕ) : Set Model :=
  {e | e ∈ family P X ∧ R ≤ r e}

/-- A normalized tail bound, with finiteness included in the assertion. -/
def Tail (P : Model → ℝ) (r : Rank) (a : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 3 ≤ X → (family P X).Finite ∧ ∀ R : ℕ, 2 ≤ R →
    X ^ (-(5/6 : ℝ)) * ((upperSet P r X R).ncard : ℝ) ≤
      K * Real.exp (-a * ((R : ℝ) * log R))

variable {P : Model → ℝ} {r : Rank} {a X : ℝ}

lemma normEq (hX : 0 < X) : X ^ (-(5/6 : ℝ)) * sizeFactor (log X) = 1 := by
  rw [Real.rpow_def_of_pos hX, sizeFactor, ← Real.exp_add]
  ring_nf
  exact exp_zero

lemma normalize {v K f : ℝ} (hX : 0 < X)
    (h : v ≤ K * sizeFactor (log X) * f) :
    X ^ (-(5/6 : ℝ)) * v ≤ K * f := by
  apply (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ X ^ (-(5/6 : ℝ)))).trans_eq
  calc
    _ = (X ^ (-(5/6 : ℝ)) * sizeFactor (log X)) * (K * f) := by ring
    _ = _ := by rw [normEq hX, one_mul]

lemma upperCount {R : ℕ} {b : ℝ} (hX : 0 < X) (h : Count (event P r (log X) R) b) :
    ((upperSet P r X R).ncard : ℝ) ≤ b := by
  have e : upperSet P r X R = {e | event P r (log X) R e} := by
    ext e
    simp only [upperSet, family, event, Set.mem_setOf_eq, exp_log hX, and_assoc]
  rw [e]
  exact h.ncard

lemma finiteFromCount {b : ℝ} (hX : 0 < X) (h : Count (event P r (log X) 0) b) :
    (family P X).Finite := by
  apply h.finite.subset
  intro e he
  exact ⟨he.1, by rw [exp_log hX]; exact he.2, Nat.zero_le _⟩

theorem Uniform.tail (H : Uniform P r a) : Tail P r a := by
  obtain ⟨K,hK,h⟩ := H
  refine ⟨K,hK,fun X hX => ?_⟩
  have hX₀ : 0 < X := by linarith
  have hx := log_le_log (by norm_num) hX
  exact ⟨finiteFromCount hX₀ (h _ hx 0), fun R _ =>
    normalize hX₀ (upperCount hX₀ (h _ hx R))⟩

/-- The height tail, with no conductor counting assumption. -/
theorem heightTail {N : Conductor} (H : EllipticRHExplicitBound N r) {ε : ℝ}
    (hε : 0 < ε) : Tail height r (1/4-ε) := (heightUniform H hε).tail

end Tails
