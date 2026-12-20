import Tails.Boxes

open Real Finset

namespace Tails

variable {N : Conductor} {r : Rank} {δ x : ℝ}

lemma heightCapacity (hx : log 3 ≤ x) :
    exp (x/2) ≤ (capacity (exp (x/2)) 1 : ℝ) ∧
    (capacity (exp (x/2)) 1 : ℝ) ≤ 2 * exp (x/2) := by
  constructor
  · simpa using capacityLower (exp (x/2)) 1
  · have h := capacityUpper (exp_pos (x/2)).le 1
    rw [Nat.cast_one, div_one] at h
    linarith only [h,expHalfOne (xPos hx).le]

lemma stepAtZero (δ x : ℝ) (R : ℕ) : stepRate δ x 0 R = rate (1/4-δ) R := by
  simp [stepRate, rate]

theorem heightUniform (H : EllipticRHExplicitBound N r) (hδ : 0 < δ) :
    Uniform height r (1/4-δ) := by
  obtain ⟨K,hK,h⟩ := progression H hδ (le_refl 0) 0
  refine ⟨6*K, by positivity, ?_⟩
  intro x hx R
  have hx0 := xPos hx
  let M := exp (x/3)
  let W := exp (x/2)
  let J := capacity W 1
  have hM : 1 ≤ M := one_le_exp_iff.mpr (by positivity)
  have hJ : 0 < J := capacityPos _ _
  obtain ⟨h₁,h₂⟩ := heightCapacity hx
  have hlog : (x-3*0)/2-0 ≤ log (capacity W 1) := by
    rw [mul_zero,sub_zero,sub_zero,le_log_iff_exp_le (by exact_mod_cast hJ)]
    exact h₁
  have hu := logIndexUpper hx hJ h₂
  have hrow (A : ℤ) (_ : A ∈ window M) :
      Count (fun e => event height r x R e ∧ e.1 = A) (K * J * stepRate δ x 0 R) := by
    apply countLine h hK hx le_rfl (by linarith) (by decide : 0 < 1)
      (by simp) hlog hu
    · rintro e ⟨⟨hg,hh,hr⟩,_⟩
      exact ⟨hg,(conductorHeight N hg).trans
        (mul_le_mul_of_nonneg_left hh.le (by norm_num)),hr⟩
    · rintro e f ⟨⟨_,he,_⟩,ha⟩ ⟨⟨_,hf,_⟩,hb⟩
      exact ⟨ha.trans hb.symm, by simp, heightSpan he.le hf.le⟩
  apply (Count.constant Prod.fst (window M)
    (P := event height r x R) (fun e he => windowMem (heightA he.2.1.le)) hrow).enlarge
  rw [stepAtZero]
  have hr := ratePos (1/4-δ) R
  calc
    _ ≤ 3*M * (K * (2*W) * rate (1/4-δ) R) := by
      exact mul_le_mul (windowBound hM)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hK.le) hr.le)
          (by positivity) (by unfold M; positivity)
    _ = _ := by
      have he : M*W = sizeFactor x := by unfold M W sizeFactor; rw [← exp_add]; ring_nf
      rw [← he]
      ring

end Tails
