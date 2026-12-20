import Tails.Period
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

open Finset Real

namespace Tails

lemma expQuadratic (x : ℝ) : Real.exp x ≤ x + Real.exp (2 * x ^ 2) := by
  by_cases hx : |x| ≤ 1
  · have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hx)
    linarith [Real.add_one_le_exp (2 * x ^ 2), sq_nonneg x]
  rw [not_le, lt_abs] at hx
  rcases hx with hx | hx
  · exact (Real.exp_le_exp.mpr (show x ≤ 2 * x ^ 2 by nlinarith)).trans
      (le_add_of_nonneg_left (by linarith))
  · have h := Real.exp_le_one_iff.mpr (show x ≤ 0 by linarith)
    nlinarith [Real.add_one_le_exp (2 * x ^ 2)]

variable {Ω ι : Type*} {I : Finset Ω} {μ : Ω → ℝ}

/-- Finite expectation. The nonnegativity and total mass conditions appear
as hypotheses whenever they are needed. -/
noncomputable def expect (I : Finset Ω) (μ f : Ω → ℝ) : ℝ := ∑ i ∈ I, μ i * f i

lemma expectConst (hm : ∑ i ∈ I, μ i = 1) (c : ℝ) :
    expect I μ (fun _ => c) = c := by
  rw [expect, ← sum_mul, hm, one_mul]

lemma expectAdd (I : Finset Ω) (μ f g : Ω → ℝ) :
    expect I μ (fun i => f i + g i) = expect I μ f + expect I μ g := by
  simp only [expect, mul_add, sum_add_distrib]

lemma expectScale (I : Finset Ω) (μ : Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    expect I μ (fun i => c * f i) = c * expect I μ f := by
  rw [expect, expect, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma expectMono (hw : ∀ i ∈ I, 0 ≤ μ i) {f g : Ω → ℝ} (h : ∀ i ∈ I, f i ≤ g i) :
    expect I μ f ≤ expect I μ g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi)

lemma expectUniform (L : ℕ) (f : ℕ → ℝ) :
    expect (range L) (fun _ => (L : ℝ)⁻¹) f = mean L f := by
  rw [expect, mean, ← mul_sum, div_eq_inv_mul]

theorem oneLaplace (hw : ∀ i ∈ I, 0 ≤ μ i) (hm : ∑ i ∈ I, μ i = 1)
    {Y : Ω → ℝ} (hz : expect I μ Y = 0) (hb : ∀ i ∈ I, |Y i| ≤ 2) (w : ℝ) :
    expect I μ (fun i => Real.exp (w * Y i)) ≤ Real.exp (8 * w ^ 2) := by
  calc
    _ ≤ expect I μ (fun i => w * Y i + Real.exp (8 * w ^ 2)) := by
      refine expectMono hw fun i hi =>
        (expQuadratic _).trans (add_le_add le_rfl (Real.exp_le_exp.mpr ?_))
      have h₁ : Y i ^ 2 ≤ 2 ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb i hi) _
      rw [mul_pow]
      linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg w)]
    _ = _ := by rw [expectAdd, expectScale, hz, mul_zero, zero_add, expectConst hm]

def Independent (L : ℕ) (S : Finset ι) (Y : ι → ℕ → ℝ) : Prop :=
  ∀ F : ι → ℝ → ℝ, mean L (fun i => ∏ p ∈ S, F p (Y p i)) =
    ∏ p ∈ S, mean L (fun i => F p (Y p i))

/-- Independence expressed through factorization of arbitrary products. -/
def Factors (I : Finset Ω) (μ : Ω → ℝ) (S : Finset ι) (Y : ι → Ω → ℝ) : Prop :=
  ∀ F : ι → ℝ → ℝ, expect I μ (fun i => ∏ p ∈ S, F p (Y p i)) =
    ∏ p ∈ S, expect I μ (fun i => F p (Y p i))

/-- Neither symmetry nor identical distributions are needed. -/
theorem laplace (hw : ∀ i ∈ I, 0 ≤ μ i) (hm : ∑ i ∈ I, μ i = 1)
    {S : Finset ι} {Y : ι → Ω → ℝ} (hi : Factors I μ S Y)
    (hz : ∀ p ∈ S, expect I μ (Y p) = 0)
    (hb : ∀ p ∈ S, ∀ i ∈ I, |Y p i| ≤ 2) (b : ι → ℝ) (t : ℝ) :
    expect I μ (fun i => Real.exp (t * ∑ p ∈ S, b p * Y p i)) ≤
      Real.exp (8 * t ^ 2 * ∑ p ∈ S, b p ^ 2) := by
  have he (i : Ω) : Real.exp (t * ∑ p ∈ S, b p * Y p i) =
      ∏ p ∈ S, Real.exp (t * b p * Y p i) := by
    rw [mul_sum, Real.exp_sum]
    exact prod_congr rfl fun p _ => by rw [mul_assoc]
  simp_rw [he]
  have h := hi (fun p v => Real.exp (t * b p * v))
  rw [h, mul_sum, Real.exp_sum]
  apply prod_le_prod
  · exact fun _ _ => sum_nonneg fun i hi' => mul_nonneg (hw i hi') (Real.exp_pos _).le
  intro p hp
  rw [mul_assoc, ← mul_pow]
  exact oneLaplace hw hm (hz p hp) (hb p hp) _

end Tails
