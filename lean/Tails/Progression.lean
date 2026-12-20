import Tails.Rate

open Real Finset Filter

namespace Tails

/-- Uniform conclusion on index sets. The same constant works in every strip. -/
def IndexEstimate (N : Conductor) (r : Rank) (δ G M K : ℝ) : Prop :=
  ∀ x q : ℝ, log 3 ≤ x → 0 ≤ q → 3*q ≤ x →
    ∀ D J R : ℕ, 0 < D → log D ≤ M*x → 0 < J → (x-3*q)/2-G ≤ log J → log J ≤ 2*x →
    ∀ A B : ℤ, ∀ I : Finset ℕ, (∀ t ∈ I, t ≤ J) →
      (∀ t ∈ I, Eligible N r x R (A, point B D t)) →
      (I.card : ℝ) ≤ K * J * stepRate δ x q R

variable {N : Conductor} {r : Rank} {δ G : ℝ}

theorem progression (H : EllipticRHExplicitBound N r) (hδ : 0 < δ)
    (hG : 0 ≤ G) (M : ℝ) : ∃ K, 0 < K ∧ IndexEstimate N r δ G M K := by
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.1
    (((largeEvent H).and (detect H hδ M)).and
      ((rateEventually hδ G).and (eventually_gt_atTop (0 : ℕ))))
  let K := 32 * exp ((B₀ : ℝ)^2)
  have h₁ : 1 ≤ exp ((B₀ : ℝ)^2) := Real.one_le_exp_iff.mpr (sq_nonneg _)
  have hK : 32 ≤ K := le_mul_of_one_le_right (by norm_num) h₁
  refine ⟨K, by linarith, ?_⟩
  intro x q hx hq hu D J R hD hd hj hl hj' A B I hi he
  have hx0 := xPos hx
  rcases le_total B₀ R with hr | hr
  · obtain ⟨⟨ht,hdet⟩,⟨⟨hconst,hg⟩,hR⟩⟩ := hB₀ R hr
    rcases I.eq_empty_or_nonempty with hem | ⟨t,ht'⟩
    · rw [hem, card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (stepRatePos _ _ _ _).le
    have hev := he t ht'
    obtain ⟨hra,hrb⟩ := ht x hx _ hev
    have hy := scaleLower hδ hR (hra.trans hrb)
    have hz := (hdet x hx D hD hd _ hev).1
    have mark := markov hx0 hδ hR hj hj' hy hz A B D I hi
      (fun u hu' => (hdet x hx D hD hd _ (he u hu')).2)
    have rate := powerRate hx0 hδ hq hR hrb hconst hg
      (orderLower hx0 hδ hR hy hG hl hq hu) (orderUpper hx0 hδ hR hj hj')
    have hc : 0 < markConstant δ := zero_lt_one.trans_le (markOne _)
    exact mark.trans (mul_le_mul (mul_le_mul_of_nonneg_right hK (by positivity)) rate
      (by positivity) (mul_nonneg (by linarith) (by positivity)))
  · have hc : I.card ≤ 2 * J := by
      have hi' : I ⊆ range (J+1) := fun t ht => mem_range.mpr (Nat.lt_succ.mpr (hi t ht))
      have hb := card_le_card hi'
      rw [card_range] at hb
      omega
    calc
      _ ≤ 2 * (J : ℝ) := by exact_mod_cast hc
      _ ≤ 32 * J * (exp ((B₀ : ℝ)^2) * stepRate δ x q R) := by
        exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 32)
          (Nat.cast_nonneg J)) (le_mul_of_one_le_right (by positivity)
            (stepSmall hr hx0 hδ hq hu))
      _ = _ := by unfold K; ring

end Tails
