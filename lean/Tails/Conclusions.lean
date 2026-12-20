import Tails.Absorb

open Real

namespace Tails

def MixedTail (P : Model → ℝ) (r : Rank) (ε : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 3 ≤ X → (family P X).Finite ∧ ∀ R : ℕ, 2 ≤ R →
    X ^ (-(5/6 : ℝ)) * ((upperSet P r X R).ncard : ℝ) ≤
      K * (exp (-(1/4-ε) * ((R : ℝ)*log R)) + X ^ (-(1/18 : ℝ)+ε))

variable {N : Conductor} {r a : Rank} {ε c : ℝ}

/-- The full conductor ordering, with the power remainder. -/
theorem conductorMixed (H : EllipticRHExplicitBound N r) (T : JOPHeightTail N)
    (L : JOPLocalDensity N) (hε : 0 < ε) :
    MixedTail (conductor N) r ε := by
  let η := min (ε/2) (1/200)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have he : η ≤ ε/2 := min_le_left _ _
  have hu : η ≤ 1/200 := min_le_right _ _
  obtain ⟨K,hk,h⟩ := dyadicConductor H T L hη (by linarith)
  refine ⟨K,hk,fun X hX => ?_⟩
  have h₀ : 0 < X := by linarith
  have hx := log_le_log (by norm_num) hX
  refine ⟨finiteFromCount h₀ (h _ hx 0),fun R _ => ?_⟩
  have hm := upperCount h₀ (h _ hx R)
  rw [mixedScale,← mul_assoc] at hm
  apply (normalize h₀ hm).trans
  apply mul_le_mul_of_nonneg_left _ hk.le
  refine add_le_add (rateMono (show 1/4-ε ≤ 1/4-η by linarith) R) ?_
  rw [rpow_def_of_pos h₀,exp_le_exp,mul_comm (log X),saving]
  exact mul_le_mul_of_nonneg_right (by linarith) (xPos hx).le

theorem conductorTail (H : EllipticRHExplicitBound N r) (T : JOPHeightTail N)
    (L : JOPLocalDensity N) (hε : 0 < ε) :
    Tail (conductor N) r (1/9-ε) := (conductorUniform H T L hε).tail

theorem conductorMoment (H : EllipticRHExplicitBound N r) (T : JOPHeightTail N)
    (L : JOPLocalDensity N) (hc : 0 < c) (ha : c < 1/9) :
    ExponentialMoment (conductor N) r c := by
  have hε : 0 < (1/9-c)/2 := by linarith
  exact (conductorUniform H T L hε).moment hc (by linarith)

lemma WeakBSD.transfer (W : WeakBSD r a) (H : EllipticRHExplicitBound N r) :
    EllipticRHExplicitBound N a := by
  obtain ⟨C,hC,h⟩ := H.1
  apply mestre
  refine ⟨C,hC,fun e he z hz => ?_⟩
  rw [W e he]
  exact h e he z hz

theorem algebraicHeight (H : EllipticRHExplicitBound N r) (W : WeakBSD r a) :
    (∀ ε : ℝ, 0 < ε → Tail height a (1/4-ε)) ∧
    (∀ c : ℝ, 0 < c → c < 1/4 → ExponentialMoment height a c) :=
  ⟨fun _ hε => heightTail (W.transfer H) hε,
   fun _ hc ha => heightMoment (W.transfer H) hc ha⟩

theorem algebraicConductor (H : EllipticRHExplicitBound N r) (T : JOPHeightTail N)
    (L : JOPLocalDensity N) (W : WeakBSD r a) :
    (∀ ε : ℝ, 0 < ε → MixedTail (conductor N) a ε) ∧
    (∀ ε : ℝ, 0 < ε → Tail (conductor N) a (1/9-ε)) ∧
    (∀ c : ℝ, 0 < c → c < 1/9 → ExponentialMoment (conductor N) a c) :=
  ⟨fun _ hε => conductorMixed (W.transfer H) T L hε,
   fun _ hε => conductorTail (W.transfer H) T L hε,
   fun _ hc ha => conductorMoment (W.transfer H) T L hc ha⟩

end Tails
