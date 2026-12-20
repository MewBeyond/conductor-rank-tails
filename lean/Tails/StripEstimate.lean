import Tails.Endpoints

open Real Finset

namespace Tails

variable {N : Conductor} {r : Rank} {η : ℝ}

def Thin (N : Conductor) (r : Rank) (η K : ℝ) : Prop :=
  ∀ x q : ℝ, log 3 ≤ x → 0 ≤ q → 3*q ≤ x → ∀ R : ℕ,
    Count (Strip N r x q R) (K * sizeFactor x * mixedRate η x R * exp (-η*q))

/-- The local cover is only used after restricting the height. -/
theorem stripEstimate (H : EllipticRHExplicitBound N r) (L : JOPLocalDensity N)
    (hη : 0 < η) (hη' : η < 1) :
    ∃ K, 0 < K ∧ Thin N r η K := by
  obtain ⟨V,hv,hs⟩ := L
  obtain ⟨A,ha,hd⟩ := hs η hη hη'
  obtain ⟨K,hk,hi⟩ := progression H hη factorLog logBudget
  have hr := rowConstantPos hk
  refine ⟨rowConstant K * exp (η*log 64) * A, by positivity, ?_⟩
  intro x q hx hq hu R
  let F := rowConstant K * sizeFactor x * exp (-q/6) * stepRate η x q R
  let cost := fun d : ℕ => F * (d * density V d)
  have hmaps (e : Model) (he : Strip N r x q R e) : excess N e ∈ active q :=
    memActive.mpr (stripExcess he)
  have hfi (d : ℕ) (hd : d ∈ active q) :=
    budget hv hi hk hx hq hu (memActive.mp hd) R
  apply (Count.fibers (excess N) (active q) cost hmaps hfi).enlarge
  have hsx := sizeFactorPos x
  have hu' := stepRatePos η x q R
  have hf : 0 < F := by unfold F; positivity
  unfold cost
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (densityWeighted hη hd q) hf.le).trans
  let B := rowConstant K * exp (η*log 64) * A * sizeFactor x
  have hb : 0 < B := by unfold B; positivity
  calc
    _ = B * (exp (-q/6) * stepRate η x q R * exp (η*q)) := by unfold F B; ring
    _ ≤ B * (exp (-η*q) * mixedRate η x R) :=
      mul_le_mul_of_nonneg_left (endpoints (xPos hx) hη hq hu R) hb.le
    _ = _ := by unfold B; ring

end Tails
