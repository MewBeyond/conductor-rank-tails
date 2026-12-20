import Tails.DyadicConductor

open Real

namespace Tails

variable {N : Conductor} {r : Rank} {η x : ℝ} {R : ℕ}

lemma allCut (H : EllipticRHExplicitBound N r) (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, log 3 ≤ x → ∀ R e,
      event (conductor N) r x R e → entropy R ≤ (1/2+η)*x+B := by
  obtain ⟨B,hB,h⟩ := H.cut hη
  refine ⟨B,hB,fun x hx R e he => ?_⟩
  rcases lt_or_ge R 2 with hR | hR
  · have h0 := xPos hx
    have hu : entropy R = 0 := by
      rcases (by omega : R = 0 ∨ R = 1) with h' | h' <;> simp [entropy,h']
    rw [hu]
    positivity
  exact h x hx R hR e ⟨he.1, he.2.1.le.trans (by linarith [exp_pos x]), he.2.2⟩

lemma absorb {B : ℝ} (hx : 0 ≤ x) (hη : 0 < η) (hu : η ≤ 1/200)
    (ht : entropy R ≤ (1/2+η)*x+B) :
    mixedRate η x R ≤ (1+exp ((1/9-16*η)*B)) * rate (1/9-16*η) R := by
  let c := 1/9-16*η
  have hc : 0 ≤ c := by unfold c; linarith
  have h₁ : c * (1/2+η) ≤ saving η := by unfold c saving; nlinarith
  have h₂ : c * entropy R ≤ saving η*x + c*B := by
    linarith only [mul_le_mul_of_nonneg_left ht hc, mul_le_mul_of_nonneg_right h₁ hx]
  rw [mixedRate,add_mul,one_mul]
  refine add_le_add (rateMono (by linarith) R) ?_
  rw [rate, ← exp_add, exp_le_exp]
  unfold c at h₂
  linarith only [h₂]

lemma Uniform.lower {P : Model → ℝ} {a b : ℝ} (H : Uniform P r a) (hab : b ≤ a) :
    Uniform P r b := by
  obtain ⟨K,hk,h⟩ := H
  exact ⟨K,hk,fun x hx R => (h x hx R).enlarge
    (mul_le_mul_of_nonneg_left (rateMono hab R) (mul_pos hk (sizeFactorPos x)).le)⟩

theorem uniformInterior (H : EllipticRHExplicitBound N r) (T : JOPHeightTail N)
    (L : JOPLocalDensity N) (hη : 0 < η) (hu : η ≤ 1/200) :
    Uniform (conductor N) r (1/9-16*η) := by
  obtain ⟨K,hk,h⟩ := dyadicConductor H T L hη (by linarith)
  obtain ⟨B,_,hc⟩ := allCut H hη
  let W := 1+exp ((1/9-16*η)*B)
  have hw : 0 < W := by unfold W; positivity
  refine ⟨K*W,mul_pos hk hw,fun x hx R => ?_⟩
  by_cases he : ∃ e, event (conductor N) r x R e
  · obtain ⟨e,he⟩ := he
    have ha := absorb (xPos hx).le hη hu (hc x hx R e he)
    apply (h x hx R).enlarge
    unfold mixedScale
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left ha (mul_pos hk (sizeFactorPos _)).le).trans_eq
      (by unfold W; ring)
  exact Count.none (mul_pos (mul_pos (mul_pos hk hw) (sizeFactorPos _)) (ratePos _ _)).le
    (fun e hh => he ⟨e,hh⟩)

theorem conductorUniform (H : EllipticRHExplicitBound N r) (T : JOPHeightTail N)
    (L : JOPLocalDensity N) {ε : ℝ} (hε : 0 < ε) :
    Uniform (conductor N) r (1/9-ε) := by
  let η := min (ε/16) (1/200)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have he : η ≤ ε/16 := min_le_left _ _
  exact (uniformInterior H T L hη (min_le_right _ _)).lower (by linarith)

end Tails
