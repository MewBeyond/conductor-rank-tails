import Tails.Discard

open Real

namespace Tails

noncomputable section

def mixedScale (η x : ℝ) (R : ℕ) := sizeFactor x * mixedRate η x R

def Mixed (P : Model → ℝ) (r : Rank) (η : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ x, log 3 ≤ x → ∀ R, Count (event P r x R) (K * mixedScale η x R)

lemma mixedScaleEq (η x : ℝ) (R : ℕ) :
    mixedScale η x R = exp ((5/6)*x) * rate (1/4-η) R + exp ((5/6-saving η)*x) := by
  rw [mixedScale,sizeFactor,mixedRate,mul_add,← exp_add]
  ring_nf

lemma sizeFloor {η x : ℝ} (hη : 0 < η) (hx : log 3 ≤ x) (R : ℕ) :
    1 ≤ mixedScale η x R := by
  have ht : 0 < 5/6 - saving η := by unfold saving; linarith
  rw [mixedScaleEq]
  exact le_add_of_nonneg_of_le (mul_pos (exp_pos _) (ratePos _ _)).le
    (one_le_exp_iff.mpr (mul_pos ht (xPos hx)).le)

lemma contractPower {b : ℝ} (hb : 1/2 ≤ b) (x : ℝ) :
    exp (b*(x-log 2)) ≤ dyadicRatio (1/2) * exp (b*x) := by
  rw [dyadicRatio, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hb (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

lemma mixedContract {η : ℝ} (hη : 0 < η) (x : ℝ) (R : ℕ) :
    mixedScale η (x-log 2) R ≤ dyadicRatio (1/2) * mixedScale η x R := by
  rw [mixedScaleEq, mixedScaleEq, mul_add, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (contractPower (by norm_num) _)
    (ratePos _ _).le) (contractPower (by unfold saving; linarith) _)

variable {N : Conductor} {r : Rank} {η : ℝ}

lemma splitShell (x : ℝ) (R : ℕ) (e : Model) (he : event (conductor N) r x R e) :
    Shell N r x R e ∨ event (conductor N) r (x-log 2) R e := by
  rcases le_or_gt (exp x / 2) (conductor N e) with h | h
  · exact .inl ⟨he,h⟩
  refine .inr ⟨he.1,?_,he.2.2⟩
  rwa [exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem dyadicConductor (H : EllipticRHExplicitBound N r)
    (T : JOPHeightTail N) (L : JOPLocalDensity N) (hη : 0 < η) (hη' : η < 1) :
    Mixed (conductor N) r η := by
  obtain ⟨A,ha,hs⟩ := shellMixed H T L hη hη'
  obtain ⟨B,hb,hbottom⟩ := bottomFiniteCost T
  let z := dyadicRatio (1/2)
  have hz : 0 < z := dyadicPos _
  have hz' : z < 1 := dyadicLt (by norm_num)
  let K := (A+B)/(1-z)
  have hk : 0 < K := div_pos (add_pos ha hb) (sub_pos.mpr hz')
  have hk' : K = A+B+K*z := by
    have he : K*(1-z) = A+B := div_mul_cancel₀ _ (sub_pos.mpr hz').ne'
    linarith
  have hkB : B ≤ K := by linarith only [ha,hk',mul_pos hk hz]
  refine ⟨K,hk,fun x hx R => ?_⟩
  have hlow (y) (hy : y ≤ log 3) : Count (event (conductor N) r y R) B := by
    apply hbottom.restrict
    intro e he
    exact ⟨he.1,he.2.1.trans_le ((Real.exp_le_exp.mpr hy).trans_eq
      (Real.exp_log (by norm_num : (0 : ℝ) < 3)))⟩
  obtain ⟨n,hn⟩ : ∃ n : ℕ, x ≤ log 3 + n * log 2 := by
    have hp : 0 < log 2 := log_pos (by norm_num)
    exact ⟨⌈(x-log 3)/log 2⌉₊, by
      linarith only [(div_le_iff₀ hp).mp (Nat.le_ceil ((x-log 3)/log 2))]⟩
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hn
    exact (hlow x hn).enlarge (hkB.trans (le_mul_of_one_le_right hk.le (sizeFloor hη hx R)))
  | succ n ih =>
    have hm := sizeFloor hη hx R
    have hm' := zero_lt_one.trans_le hm
    have ht : Count (event (conductor N) r (x-log 2) R)
        ((B+K*z)*mixedScale η x R) := by
      rcases le_total (x-log 2) (log 3) with hl | hl
      · exact (hlow _ hl).enlarge ((le_add_of_nonneg_right (mul_pos hk hz).le).trans
          (le_mul_of_one_le_right (by positivity) hm))
      push_cast at hn
      apply (ih (x-log 2) hl (by linarith only [hn])).enlarge
      apply (mul_le_mul_of_nonneg_left (mixedContract hη x R) hk.le).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb.le) hm'.le
    have ha' : Count (Shell N r x R) (A * mixedScale η x R) := by
      rw [mixedScale, ← mul_assoc]
      exact hs x hx R
    apply (Count.split ha' ht (splitShell x R)).enlarge
    exact le_of_eq (by rw [← add_mul, ← add_assoc, ← hk'])

end
end Tails
