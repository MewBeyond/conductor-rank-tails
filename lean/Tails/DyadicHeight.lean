import Tails.StripEstimate

open Real Finset

namespace Tails

def Capped (N : Conductor) (r : Rank) (x q : ℝ) (R : ℕ) (e : Model) : Prop :=
  Shell N r x R e ∧ OffAxis e ∧ height e ≤ exp (x+q)

noncomputable def dyadicRatio (a : ℝ) := exp (-a*log 2)

lemma dyadicPos (a : ℝ) : 0 < dyadicRatio a := exp_pos _

lemma dyadicLt {a : ℝ} (ha : 0 < a) : dyadicRatio a < 1 :=
  exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (log_pos (by norm_num)))

lemma dyadicMono {q η : ℝ} {n : ℕ} (hη : 0 < η) (hq : n*log 2 ≤ q) :
    exp (-η*q) ≤ dyadicRatio η ^ n := by
  rw [dyadicRatio, ← Real.exp_nat_mul, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hq hη.le]

variable {N : Conductor} {r : Rank} {K η x q : ℝ} {R : ℕ}

lemma splitCap {u : ℝ} (hu : q ≤ u + log 2) {e : Model} (he : Capped N r x q R e) :
    Capped N r x u R e ∨ Strip N r x q R e := by
  by_cases hl : height e ≤ exp (x+u)
  · exact .inl ⟨he.1,he.2.1,hl⟩
  have hd := Real.exp_le_exp.mpr (show x+q ≤ (x+u)+log 2 by linarith)
  rw [Real.exp_add (x+u),Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hd
  exact .inr ⟨he.1,he.2.1,he.2.2,.inr (by linarith only [hl,hd])⟩

lemma dyadicHeight (h : Thin N r η K) (hk : 0 < K) (hη : 0 < η)
    (hx : log 3 ≤ x) (R : ℕ) (n : ℕ) (hq : 0 ≤ q) (hu : 3*q ≤ x) (hn : q ≤ n * log 2) :
    Count (Capped N r x q R)
      (K * sizeFactor x * mixedRate η x R * (1 + ∑ i ∈ range n, dyadicRatio η ^ i)) := by
  induction n generalizing q with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hn
    have : q = 0 := le_antisymm hn hq
    subst q
    simpa only [mul_zero, exp_zero, range_zero, sum_empty, add_zero] using
      (h x 0 hx hq hu R).restrict (Q := Capped N r x 0 R)
        (fun e he => ⟨he.1, he.2.1, he.2.2, .inl rfl⟩)
  | succ n ih =>
    push_cast at hn
    have hs := sizeFactorPos x
    have hm := mixedPos η x R
    have hd := dyadicPos η
    rw [sum_range_succ, ← add_assoc, mul_add _ (1 + _)]
    rcases le_total q (n * log 2) with hl | hl
    · exact (ih hq hu hl).enlarge (le_add_of_nonneg_right (by positivity))
    have hl' : 0 ≤ n * log 2 := mul_nonneg (by positivity) (log_nonneg (by norm_num))
    exact Count.split (ih hl' (by linarith only [hu,hl]) le_rfl)
      ((h x q hx hq hu R).enlarge (mul_le_mul_of_nonneg_left (dyadicMono hη hl) (by positivity)))
      (fun _ he => splitCap (by linarith only [hn]) he)

theorem boundedHeightShell (h : Thin N r η K) (hk : 0 < K) (hη : 0 < η)
    (hx : log 3 ≤ x) (R : ℕ) :
    Count (Capped N r x (x/3) R)
      (K * (1+1/(1-dyadicRatio η)) * sizeFactor x * mixedRate η x R) := by
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  let n := ⌈x/3 / log 2⌉₊
  have hn : x/3 ≤ n * log 2 := (div_le_iff₀ h2).mp (Nat.le_ceil _)
  have hx0 := xPos hx
  apply (dyadicHeight h hk hη hx R n (by positivity) (by linarith) hn).enlarge
  have hs := sizeFactorPos x
  have hm := mixedPos η x R
  have h₁ := geometricBound (dyadicPos η).le (dyadicLt hη) n
  exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) h₁)
    (by positivity : 0 ≤ K * sizeFactor x * mixedRate η x R)).trans_eq (by ring)

end Tails
