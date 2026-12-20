import Tails.Exponential
import Tails.Mestre

open Finset Real

namespace Tails

def OffAxis (e : Model) : Prop := e.1 ≠ 0 ∧ e.2 ≠ 0

/-- The two counts used from Proposition 3.2. -/
def JOPHeightTail (N : Conductor) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X →
    (∀ Y : ℝ, 0 < Y →
      Count (fun e => Good e ∧ conductor N e < X ∧ OffAxis e ∧ Y < height e / conductor N e)
        (K * X ^ (5/6 + η) * Y ^ (-(1/6 : ℝ)))) ∧
    Count (fun e => Good e ∧ conductor N e < X ∧ ¬OffAxis e)
      (K * X ^ (1/2 + η))

/-- Local periods. The two small primes enter through the common factor. -/
def localFactor : ℕ := 6 ^ 10
def periodA (d : ℕ) := localFactor * d
def periodB (d : ℕ) := localFactor * d ^ 2

def residue (d : ℕ) (B : ℤ) := (B % (periodB d : ℤ)).toNat

abbrev Cover := ℕ → ℤ → Finset ℕ

noncomputable section

def fraction (V : Cover) (d : ℕ) (A : ℤ) : ℝ := (V d A).card / (periodB d : ℝ)

def density (V : Cover) (d : ℕ) :=
  mean (periodA d) (fun i => fraction V d i)

def Covers (N : Conductor) (V : Cover) : Prop :=
  (∀ d, 0 < d → ∀ A, V d A ⊆ range (periodB d)) ∧
  (∀ e, Good e → OffAxis e → residue (excess N e) e.2 ∈ V (excess N e) e.1) ∧
  (∀ d, 0 < d → Function.Periodic (fraction V d) (periodA d : ℤ))

def DensitySum (V : Cover) (η K : ℝ) : Prop :=
  ∀ T : Finset ℕ, (∀ d ∈ T, 0 < d) → ∑ d ∈ T, (d : ℝ) ^ (1-η) * density V d ≤ K

/-- Diagonal local information extracted from Lemma 4.2. -/
def JOPLocalDensity (N : Conductor) : Prop :=
  ∃ V : Cover, Covers N V ∧
    ∀ η : ℝ, 0 < η → η < 1 → ∃ K : ℝ, 0 < K ∧ DensitySum V η K

lemma localFactorPos : 0 < localFactor := pow_pos (by decide : 0 < (6 : ℕ)) 10

lemma periodAPos {d : ℕ} (h : 0 < d) : 0 < periodA d :=
  Nat.mul_pos localFactorPos h

lemma periodBPos {d : ℕ} (h : 0 < d) : 0 < periodB d :=
  Nat.mul_pos localFactorPos (pow_pos h _)

lemma fractionNonneg (V : Cover) (d : ℕ) (A : ℤ) : 0 ≤ fraction V d A :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma densityNonneg (V : Cover) (d : ℕ) : 0 ≤ density V d :=
  meanNonneg fun _ => fractionNonneg _ _ _

lemma residueDiff {d : ℕ} (h : 0 < d) {A B : ℤ} (he : residue d A = residue d B) :
    (periodB d : ℤ) ∣ B - A := by
  have hp : (periodB d : ℤ) ≠ 0 := by exact_mod_cast (periodBPos h).ne'
  apply Int.modEq_iff_dvd.mp
  change A % (periodB d : ℤ) = B % (periodB d : ℤ)
  rw [← Int.toNat_of_nonneg (Int.emod_nonneg A hp),
      ← Int.toNat_of_nonneg (Int.emod_nonneg B hp)]
  exact congrArg Nat.cast he

lemma fractionCount (V : Cover) {d : ℕ} (hd : 0 < d) (A : ℤ) :
    (V d A).card = (periodB d : ℝ) * fraction V d A :=
  (mul_div_cancel₀ _ (by exact_mod_cast (periodBPos hd).ne')).symm

end
end Tails
