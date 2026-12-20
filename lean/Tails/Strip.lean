import Tails.Local

open Real

namespace Tails

noncomputable section

def Shell (N : Conductor) (r : Rank) (x : ℝ) (R : ℕ) (e : Model) : Prop :=
  event (conductor N) r x R e ∧ exp x / 2 ≤ conductor N e

def Strip (N : Conductor) (r : Rank) (x q : ℝ) (R : ℕ) (e : Model) : Prop :=
  Shell N r x R e ∧ OffAxis e ∧ height e ≤ exp (x+q) ∧
    (q = 0 ∨ exp (x+q)/2 < height e)

def width (x q : ℝ) (d : ℕ) : ℝ := d * exp ((x-q)/2)

def side (x q : ℝ) : ℝ := exp ((x+q)/3)

def widthIndex (x q : ℝ) (d : ℕ) := capacity (width x q d) (periodB d)

def Within (q : ℝ) (d : ℕ) : Prop := 0 < d ∧ (d : ℝ) ≤ 64*exp q

variable {N : Conductor} {r : Rank} {R d : ℕ} {x q : ℝ} {e : Model}

lemma widthPos (x q : ℝ) (hd : 0 < d) : 0 < width x q d := by unfold width; positivity

lemma shellEligible (h : Shell N r x R e) : Eligible N r x R e :=
  ⟨h.1.1, h.1.2.1.le.trans (by linarith [exp_pos x]), h.1.2.2⟩

lemma stripExcess (h : Strip N r x q R e) : Within q (excess N e) := by
  have hg := h.1.1.1
  have hn := h.1.2
  have ht := h.2.2.1
  rw [exp_add] at ht
  refine ⟨excessPos N hg, ?_⟩
  apply (mul_le_mul_iff_right₀ (exp_pos x)).mp
  linarith only [ht, discHeight e, discEq N hg,
    mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) (excess N e))]

lemma stripDiscriminant (h : Strip N r x q R e) (hd : excess N e = d) :
    |(form e : ℝ)| < d * exp x / 16 := by
  obtain ⟨hg, hn, _⟩ := h.1.1
  have h₁ := discEq N hg
  have hd' : 0 < d := hd ▸ excessPos N hg
  rw [hd, discCast] at h₁
  linarith only [h₁, mul_lt_mul_of_pos_right hn
    (show 0 < (d : ℝ) by positivity)]

lemma stripLowerB (h : Strip N r x q R e) (hd : excess N e = d) (hsmall : (d : ℝ) < exp q) :
    exp ((x+q)/2) / 12 ≤ |(e.2 : ℝ)| := by
  have hd' : 0 < d := hd ▸ excessPos N h.1.1.1
  have hq : q ≠ 0 := by
    intro hq
    rw [hq,exp_zero] at hsmall
    exact hsmall.not_ge (by exact_mod_cast hd')
  have hlo := h.2.2.2.resolve_left hq
  have hF := stripDiscriminant h hd
  have h₀ := abs_add_le ((form e : ℝ)) (-(27 * (e.2 : ℝ) ^ 2))
  rw [show (form e : ℝ) + -(27 * (e.2 : ℝ) ^ 2) = 4 * (e.1 : ℝ)^3 by rw [formCast]; ring,
    abs_neg, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 27 * (e.2 : ℝ)^2)] at h₀
  have h₁ : 27 * (e.2 : ℝ)^2 > exp (x+q)/4 := by
    rw [height, lt_max_iff] at hlo
    rw [exp_add] at hlo ⊢
    rcases hlo with hh | hh <;>
      linarith only [hh, h₀, hF, mul_lt_mul_of_pos_right hsmall (exp_pos x), sq_nonneg (e.2 : ℝ)]
  by_contra! hlt
  have h₂ := pow_lt_pow_left₀ hlt (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs,div_pow,expTwo] at h₂
  linarith only [h₁,h₂,exp_pos (x+q)]

def sideSign (e : Model) := decide (0 ≤ e.2)

lemma signSum {f : Model} (h : sideSign e = sideSign f) :
    |(e.2 : ℝ)| ≤ |(f.2 : ℝ)+e.2| := by
  have hs : (0 ≤ e.2 ↔ 0 ≤ f.2) := by simpa [sideSign] using h
  by_cases he : 0 ≤ e.2
  · have he' : (0 : ℝ) ≤ e.2 := by exact_mod_cast he
    have hf' : (0 : ℝ) ≤ f.2 := by exact_mod_cast hs.mp he
    rw [abs_of_nonneg he', abs_of_nonneg (add_nonneg hf' he')]
    exact le_add_of_nonneg_left hf'
  · have he' : (e.2 : ℝ) < 0 := by exact_mod_cast lt_of_not_ge he
    have hf' : (f.2 : ℝ) < 0 := by exact_mod_cast lt_of_not_ge (mt hs.mpr he)
    rw [abs_of_neg he', abs_of_neg (add_neg hf' he')]
    linarith

end
end Tails
