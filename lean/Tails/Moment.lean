import Tails.Laplace
import Mathlib.Data.Real.Sqrt

open Finset

namespace Tails

lemma powerByExp {t : ℝ} (ht : 0 < t) (x : ℝ) {k : ℕ} (hk : 0 < k) :
    x ^ (2*k) ≤ (2 * k / t) ^ (2*k) * (Real.exp (t*x) + Real.exp (-t*x)) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let u := t * |x| / (2 * k)
  have h : |x| ≤ 2 * k / t * Real.exp u := by
    have hu : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hx : 2 * k / t * u = |x| := by unfold u; field_simp
    exact hx.ge.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h (2*k)
  rw [mul_pow, ← Real.exp_nat_mul, pow_mul, sq_abs, ← pow_mul] at hsq
  refine hsq.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [show ((2*k : ℕ) : ℝ) * u = t * |x| by unfold u; push_cast; field_simp]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma balance {V : ℝ} (hv : 0 < V) {k : ℕ} (hk : 0 < k) :
    ∃ t : ℝ, 0 < t ∧
      (2 * k / t) ^ (2*k) * (Real.exp (8 * t ^ 2 * V) + Real.exp (8 * (-t) ^ 2 * V)) ≤
      (8 * Real.exp 8 * k * V) ^ k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let t := Real.sqrt (k / V)
  have ht : 0 < t := by unfold t; positivity
  have ht2 : t ^ 2 = k / V := Real.sq_sqrt (by positivity)
  refine ⟨t, ht, ?_⟩
  have e : (2 * k / t) ^ 2 = 4 * k * V := by
    rw [div_pow, ht2]
    field_simp
    ring
  have a : 8 * t ^ 2 * V = (k : ℝ) * 8 := by rw [ht2]; field_simp
  rw [neg_sq, a, Real.exp_nat_mul, pow_mul, e]
  have hb : (2 : ℝ) ≤ 2 ^ k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ k from hk)
  calc
    _ = 2 * ((4 * k * V) ^ k * Real.exp 8 ^ k) := by ring
    _ ≤ 2 ^ k * ((4 * k * V) ^ k * Real.exp 8 ^ k) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by rw [← mul_pow, ← mul_pow]; congr 1; ring

variable {L : ℕ}

noncomputable def momentConstant : ℝ := 8 * Real.exp 8

lemma momentConstantPos : 0 < momentConstant := by unfold momentConstant; positivity

variable {Ω ι : Type*} {I : Finset Ω} {μ : Ω → ℝ}

theorem fromLaplace (hw : ∀ i ∈ I, 0 ≤ μ i) {S : Ω → ℝ} {V : ℝ} (hv : 0 < V)
    (h : ∀ t : ℝ, expect I μ (fun i => Real.exp (t * S i)) ≤ Real.exp (8 * t ^ 2 * V))
    {k : ℕ} (hk : 0 < k) :
    expect I μ (fun i => S i ^ (2*k)) ≤ (momentConstant * k * V) ^ k := by
  obtain ⟨t,ht,he⟩ := balance hv hk
  refine (expectMono hw fun i _ => powerByExp ht (S i) hk).trans ?_
  rw [expectScale, expectAdd]
  exact (mul_le_mul_of_nonneg_left (add_le_add (h t) (h (-t))) (by positivity)).trans he

/-- The full finite probability statement, including zero weights, zero order
and zero variance. The weights need not be rational. -/
theorem weightedMoment (hw : ∀ i ∈ I, 0 ≤ μ i) (hm : ∑ i ∈ I, μ i = 1)
    {S : Finset ι} {Y : ι → Ω → ℝ} (hi : Factors I μ S Y)
    (hz : ∀ p ∈ S, expect I μ (Y p) = 0)
    (hb : ∀ p ∈ S, ∀ i ∈ I, |Y p i| ≤ 2) (b : ι → ℝ) (k : ℕ) :
    expect I μ (fun i => (∑ p ∈ S, b p * Y p i) ^ (2*k)) ≤
      (momentConstant * k * ∑ p ∈ S, b p ^ 2) ^ k := by
  by_cases hk : k = 0
  · simp [hk, expectConst hm]
  have hn : 0 ≤ ∑ p ∈ S, b p ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases hn.eq_or_lt with he | hv
  · have hzero (p) (hp : p ∈ S) : b p = 0 := by
      have h := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (b i))).mp he.symm p hp
      exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h
    have hmean (i : Ω) : ∑ p ∈ S, b p * Y p i = 0 :=
      sum_eq_zero (fun p hp => by rw [hzero p hp, zero_mul])
    simp only [hmean, ← he, mul_zero, zero_pow hk, zero_pow (mul_ne_zero (by decide : (2 : ℕ) ≠ 0) hk),
      expectConst hm, le_refl]
  exact fromLaplace hw hv (laplace hw hm hi hz hb b) (Nat.pos_of_ne_zero hk)

/-- Apply the finite probability bound to the uniform distribution on residues. -/
theorem moment (hl : 0 < L) {S : Finset ι} {Y : ι → ℕ → ℝ}
    (hi : Independent L S Y) (hz : ∀ p ∈ S, mean L (Y p) = 0)
    (hb : ∀ p ∈ S, ∀ i, |Y p i| ≤ 2) (b : ι → ℝ) (k : ℕ) :
    mean L (fun i => (∑ p ∈ S, b p * Y p i) ^ (2*k)) ≤
      (momentConstant * k * ∑ p ∈ S, b p ^ 2) ^ k := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have hw : ∀ i ∈ range L, 0 ≤ (fun _ : ℕ => (L : ℝ)⁻¹) i :=
    fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg L)
  have hm : ∑ _i ∈ range L, (L : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ hL]
  have hf : Factors (range L) (fun _ => (L : ℝ)⁻¹) S Y := by
    simpa only [Factors, expectUniform, Independent] using hi
  rw [← expectUniform]
  exact weightedMoment hw hm hf (fun p h => by rw [expectUniform, hz p h])
    (fun p h i _ => hb p h i) b k

end Tails
