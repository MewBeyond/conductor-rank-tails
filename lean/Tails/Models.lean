import Tails.Score
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real

namespace Tails

abbrev Model := ℤ × ℤ
abbrev Rank := Model → ℕ

def form (e : Model) : ℤ := 4 * e.1 ^ 3 + 27 * e.2 ^ 2

def disc (e : Model) : ℕ := 16 * (form e).natAbs

def Good (e : Model) : Prop :=
  form e ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬((p : ℤ) ^ 4 ∣ e.1 ∧ (p : ℤ) ^ 6 ∣ e.2)

/-- Conductor data on the short models. The codomain records the integral
discriminant divisibility, including the possible nonminimal factors. -/
abbrev Conductor := (e : Model) → {n : ℕ // Good e → 0 < n ∧ n ∣ disc e}

def nVal (N : Conductor) (e : Model) : ℕ := (N e).val

def excess (N : Conductor) (e : Model) : ℕ := disc e / nVal N e

def WeakBSD (r a : Rank) : Prop := ∀ e, Good e → a e = r e

noncomputable section

def height (e : Model) : ℝ := max (4 * |(e.1 : ℝ)| ^ 3) (27 * (e.2 : ℝ) ^ 2)

def conductor (N : Conductor) (e : Model) : ℝ := nVal N e

def entropy (R : ℕ) : ℝ := (R : ℝ) * log R

def Eligible (N : Conductor) (r : Rank) (x : ℝ) (R : ℕ) (e : Model) : Prop :=
  Good e ∧ conductor N e ≤ 32 * exp x ∧ R ≤ r e

/-- Analytic input, with an absolute explicit-formula error and a uniform
Mestre cutoff with an additive constant for each positive slack. -/
def EllipticRHExplicitBound (N : Conductor) (r : Rank) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ e, Good e → ∀ z : ℝ, 2 ≤ z →
    (r e : ℝ) * log z ≤ log (conductor N e) + C * log z + 2 * |score z 1 e.1 e.2|) ∧
  ∀ ν : ℝ, 0 < ν → ∃ B : ℝ, 0 ≤ B ∧
    ∀ X : ℝ, 3 ≤ X → ∀ R : ℕ, 2 ≤ R → ∀ e, Good e →
      conductor N e ≤ 32 * X → R ≤ r e → entropy R ≤ (1/2 + ν) * log X + B

variable {N : Conductor} {r : Rank} {e : Model} {x : ℝ}

lemma lowerX (hx : log 3 ≤ x) : 1 / 2 ≤ x :=
  logTwoLower.trans ((log_le_log (by norm_num) (by norm_num : (2 : ℝ) ≤ 3)).trans hx)

lemma xPos (hx : log 3 ≤ x) : 0 < x := lt_of_lt_of_le (by norm_num) (lowerX hx)

lemma expBound (hx : log 3 ≤ x) : 3 ≤ exp x :=
  (log_le_iff_le_exp (by norm_num)).mp hx

lemma entropyNonneg (R : ℕ) : 0 ≤ entropy R := by
  cases R with
  | zero => simp [entropy]
  | succ R => exact mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast Nat.succ_pos R))

lemma formCast (e : Model) :
    (form e : ℝ) = 4 * (e.1 : ℝ) ^ 3 + 27 * (e.2 : ℝ) ^ 2 := by
  unfold form
  push_cast
  rfl

lemma discCast (e : Model) : (disc e : ℝ) = 16 * |(form e : ℝ)| := by
  simp [disc]

lemma discPos (h : Good e) : 0 < disc e := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr h.1)

lemma discHeight (e : Model) : (disc e : ℝ) ≤ 32 * height e := by
  have h1 : 4 * |(e.1 : ℝ)| ^ 3 ≤ height e := le_max_left _ _
  have h2 : 27 * (e.2 : ℝ) ^ 2 ≤ height e := le_max_right _ _
  rw [discCast, formCast]
  have hu := abs_add_le (4 * (e.1 : ℝ) ^ 3) (27 * (e.2 : ℝ) ^ 2)
  rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 27 * (e.2 : ℝ) ^ 2)] at hu
  linarith

lemma conductorPos (N : Conductor) (h : Good e) : 0 < conductor N e :=
  Nat.cast_pos.mpr ((N e).property h).1

lemma conductorHeight (N : Conductor) (h : Good e) : conductor N e ≤ 32 * height e := by
  apply le_trans _ (discHeight e)
  exact Nat.cast_le.mpr (Nat.le_of_dvd (discPos h) ((N e).property h).2)

lemma discEq (N : Conductor) (h : Good e) :
    conductor N e * excess N e = (disc e : ℝ) := by
  rw [conductor, ← Nat.cast_mul, excess, nVal, Nat.mul_div_cancel' ((N e).property h).2]

lemma excessPos (N : Conductor) (h : Good e) : 0 < excess N e := by
  have h' := Nat.mul_div_cancel' ((N e).property h).2
  exact Nat.pos_of_ne_zero fun he => (discPos h).ne' (h'.symm.trans
    ((congrArg (fun v => nVal N e * v) he).trans (Nat.mul_zero _)))

lemma EllipticRHExplicitBound.cut (H : EllipticRHExplicitBound N r)
    {ν : ℝ} (hv : 0 < ν) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, log 3 ≤ x → ∀ R : ℕ, 2 ≤ R → ∀ e,
      Eligible N r x R e → entropy R ≤ (1/2 + ν) * x + B := by
  obtain ⟨B,hB,h⟩ := H.2 ν hv
  refine ⟨B,hB,fun x hx R hR e he => ?_⟩
  simpa only [log_exp] using h (exp x) (expBound hx) R hR e he.1 he.2.1 he.2.2

end
end Tails
