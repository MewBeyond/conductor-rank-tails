import Tails.DyadicHeight

open Real

namespace Tails

def Exceptional (N : Conductor) (x : ℝ) (e : Model) : Prop :=
  Good e ∧ conductor N e < exp x ∧ (¬OffAxis e ∨ exp (x+x/3) < height e)

variable {N : Conductor} {x η : ℝ}

lemma exceptionPowers (hx : 0 < x) (hη : 0 < η) :
    exp x ^ (5/6 + η) * exp (x/3) ^ (-(1/6 : ℝ)) ≤ sizeFactor x * exp (-saving η*x) ∧
    exp x ^ (1/2 + η) ≤ sizeFactor x * exp (-saving η*x) := by
  simp only [Real.rpow_def_of_pos (exp_pos _), log_exp, sizeFactor, saving, ← exp_add, exp_le_exp]
  constructor <;> linarith only [hx,mul_pos hη hx]

theorem discard (T : JOPHeightTail N) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, log 3 ≤ x →
      Count (Exceptional N x) (K * sizeFactor x * exp (-saving η*x)) := by
  obtain ⟨K,hk,h⟩ := T η hη
  refine ⟨2*K, by positivity, fun x hx => ?_⟩
  have hx' := xPos hx
  obtain ⟨h₁,h₂⟩ := h (exp x) (one_le_exp_iff.mpr hx'.le)
  have hc := h₁ (exp (x/3)) (exp_pos _)
  have hsub (e) (he : Exceptional N x e) :
      (Good e ∧ conductor N e < exp x ∧ OffAxis e ∧ exp (x/3) < height e / conductor N e) ∨
      (Good e ∧ conductor N e < exp x ∧ ¬OffAxis e) := by
    obtain ⟨hg,hn,hu⟩ := he
    by_cases ha : OffAxis e
    · refine .inl ⟨hg, hn, ha, (lt_div_iff₀ (conductorPos N hg)).mpr ?_⟩
      have hb := hu.resolve_left (not_not.mpr ha)
      rw [exp_add, mul_comm] at hb
      exact (mul_lt_mul_of_pos_left hn (exp_pos _)).trans hb
    exact .inr ⟨hg,hn,ha⟩
  obtain ⟨hA,hB⟩ := exceptionPowers hx' hη
  apply (Count.split hc h₂ hsub).enlarge
  linarith only [mul_le_mul_of_nonneg_left hA hk.le, mul_le_mul_of_nonneg_left hB hk.le]

theorem bottomFiniteCost (T : JOPHeightTail N) :
    ∃ B : ℝ, 0 < B ∧ Count (fun e => Good e ∧ conductor N e < 3) B := by
  obtain ⟨K,hk,h⟩ := discard T (by norm_num : (0 : ℝ) < 1/100)
  have hx : 0 < log 3 := log_pos (by norm_num)
  have hh := heightCountBox (show 0 ≤ log 3 + log 3/3 by positivity)
  have a := sizeFactorPos (log 3 + log 3/3)
  have b := sizeFactorPos (log 3)
  refine ⟨_,?_, Count.split (h _ le_rfl) hh ?_⟩
  · positivity
  intro e he
  rcases le_or_gt (height e) (exp (log 3 + log 3/3)) with hu | hu
  · exact .inr hu
  exact .inl ⟨he.1,by rw [exp_log (by norm_num : (0 : ℝ) < 3)]; exact he.2,.inr hu⟩

theorem shellMixed {r : Rank} (H : EllipticRHExplicitBound N r)
    (T : JOPHeightTail N) (L : JOPLocalDensity N) (hη : 0 < η) (hη' : η < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, log 3 ≤ x → ∀ R,
      Count (Shell N r x R) (A * sizeFactor x * mixedRate η x R) := by
  obtain ⟨K,hk,ht⟩ := stripEstimate H L hη hη'
  obtain ⟨C,hc,hd⟩ := discard T hη
  let B := K * (1 + 1 / (1 - dyadicRatio η))
  have hB : 0 < B :=
    mul_pos hk (add_pos zero_lt_one (div_pos zero_lt_one (sub_pos.mpr (dyadicLt hη))))
  refine ⟨C+B, add_pos hc hB, fun x hx R => ?_⟩
  have hcap := boundedHeightShell ht hk hη hx R
  have hm : ∀ e, Shell N r x R e → Exceptional N x e ∨ Capped N r x (x/3) R e := by
    intro e hs
    by_cases ha : OffAxis e
    · rcases le_or_gt (height e) (exp (x+x/3)) with hh | hh
      · exact .inr ⟨hs,ha,hh⟩
      exact .inl ⟨hs.1.1,hs.1.2.1,.inr hh⟩
    exact .inl ⟨hs.1.1,hs.1.2.1,.inl ha⟩
  apply (Count.split (hd x hx) hcap hm).enlarge
  rw [add_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (ratePos _ _).le) (mul_pos hc (sizeFactorPos _)).le) le_rfl

end Tails
