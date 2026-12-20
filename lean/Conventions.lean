import Tails.Conclusions

/-!
Checks against ordinary integer pairs, a Legendre sum, real powers
and unnormalized cardinalities. All three external mathematical
interfaces below are transparent, and rank equality is separate.
-/

open Real Finset

namespace Tails.Standard

noncomputable section

def primitive (e : ℤ × ℤ) : Prop :=
  4 * e.1 ^ 3 + 27 * e.2 ^ 2 ≠ 0 ∧
    ∀ p : ℕ, p.Prime → (¬ (p : ℤ) ^ 4 ∣ e.1) ∨ (¬ (p : ℤ) ^ 6 ∣ e.2)

theorem primitive_iff (e : ℤ × ℤ) : primitive e ↔ Good e := by
  simp only [primitive, Good, form, not_and_or]

def H (e : ℤ × ℤ) : ℕ := max (4 * e.1.natAbs ^ 3) (27 * e.2.natAbs ^ 2)

theorem height_cast (e : ℤ × ℤ) : (H e : ℝ) = height e := by
  simp [H, height]

theorem conductor_data (N : Conductor) {e : ℤ × ℤ} (he : primitive e) :
    0 < (N e).val ∧ (N e).val ∣ 16 * (4 * e.1 ^ 3 + 27 * e.2 ^ 2).natAbs :=
  (N e).property ((primitive_iff e).mp he)

def lambda (p : ℕ) (A B : ℤ) : ℝ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    (-((∑ t : ZMod p, legendreSym p ((t.val : ℤ)^3 + A*t.val + B) : ℤ) : ℝ) / Real.sqrt p)
  else 0

theorem legendre_row (p : ℕ) (A B : ℤ) : lambda p A B = lam p A B := by
  by_cases hp : p.Prime
  · letI : Fact p.Prime := ⟨hp⟩
    rw [lambda, dif_pos hp, lamEq, row, charSum]
    simp [legendreSym]
  · simp [lambda,lam,hp]

def primeSum (z : ℝ) (e : ℤ × ℤ) :=
  ∑ p ∈ Icc 101 ⌊z⌋₊ with p.Prime, lambda p e.1 e.2 * (log p / √p) * (1 - log p / log z)

theorem prime_sum_eq (z : ℝ) (e : ℤ × ℤ) : primeSum z e = score z 1 e.1 e.2 := by
  have hs : (Icc 101 ⌊z⌋₊).filter Nat.Prime = primes z 1 := by
    ext p
    simp only [primes, mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,hp⟩
      exact ⟨by omega,hp,by omega,hp.not_dvd_one⟩
    · rintro ⟨h,hp,hg,_⟩
      exact ⟨⟨by omega,by omega⟩,hp⟩
  rw [primeSum,hs,score]
  refine sum_congr rfl fun p _ => ?_
  rw [legendre_row,coeff]
  ring

def Formula (N : Conductor) (r : (ℤ × ℤ) → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ e, primitive e → ∀ z : ℝ, 2 ≤ z →
    (r e : ℝ) * log z ≤ log (N e).val + C * log z + 2 * |primeSum z e|

theorem formula_iff (N : Conductor) (r : Rank) :
    Formula N r ↔ EllipticRHExplicitBound N r := by
  simp only [Formula, primitive_iff, prime_sum_eq]
  exact ⟨mestre, fun h => h.1⟩

theorem count_iff {α : Type*} (P : α → Prop) (b : ℝ) :
    Count P b ↔ {e | P e}.Finite ∧ ({e | P e}.ncard : ℝ) ≤ b := by
  refine ⟨fun h => ⟨h.finite,h.ncard⟩, ?_⟩
  rintro ⟨hf,hb⟩ s hs
  have ht : s ⊆ hf.toFinset := fun e he => hf.mem_toFinset.mpr (hs e he)
  rw [Set.ncard_eq_toFinset_card _ hf] at hb
  exact (Nat.cast_le.mpr (card_le_card ht)).trans hb

def localMean (V : Cover) (d : ℕ) : ℝ :=
  (∑ i ∈ range (6^10*d), ((V d i).card : ℝ) / ((6^10*d^2 : ℕ) : ℝ)) / ((6^10*d : ℕ) : ℝ)

theorem local_mean_eq (V : Cover) (d : ℕ) : localMean V d = density V d := rfl

def summand (V : Cover) (η : ℝ) (d : ℕ) : ℝ :=
  if 0 < d then (d : ℝ) ^ (1-η) * localMean V d else 0

lemma term_nonneg (V : Cover) (η : ℝ) (d : ℕ) : 0 ≤ summand V η d := by
  rw [summand,local_mean_eq]
  split
  · exact mul_nonneg (by positivity) (densityNonneg _ _)
  exact le_rfl

theorem density_iff (V : Cover) (η : ℝ) :
    (∃ K : ℝ, 0 < K ∧ DensitySum V η K) ↔ Summable (summand V η) := by
  constructor
  · rintro ⟨K,_,h⟩
    refine summable_of_sum_le (c := K) (fun i => term_nonneg V η i) (fun T => ?_)
    simp only [summand,local_mean_eq,← sum_filter]
    exact h _ fun _ hi => (mem_filter.mp hi).2
  · intro h
    refine ⟨1+|∑' d, summand V η d|, by positivity, ?_⟩
    intro T ht
    have he : ∑ d ∈ T, (d : ℝ) ^ (1-η) * density V d = ∑ d ∈ T, summand V η d :=
      sum_congr rfl fun d hd => by rw [summand,if_pos (ht d hd),local_mean_eq]
    rw [he]
    exact (h.sum_le_tsum T fun d _ => term_nonneg V η d).trans
      ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))

def quotient (N : Conductor) (e : ℤ × ℤ) : ℕ :=
  (16 * (4 * e.1 ^ 3 + 27 * e.2 ^ 2).natAbs) / (N e).val

theorem quotient_exact (N : Conductor) {e : ℤ × ℤ} (he : primitive e) :
    (N e).val * quotient N e = 16 * (4 * e.1 ^ 3 + 27 * e.2 ^ 2).natAbs :=
  Nat.mul_div_cancel' (conductor_data N he).2

lemma period_iff (V : Cover) {d : ℕ} (hd : 0 < d) :
    Function.Periodic (fraction V d) (periodA d : ℤ) ↔
      ∀ A, (V d (A + ((6^10*d : ℕ) : ℤ))).card = (V d A).card := by
  constructor
  · intro h A
    have hh : ((V d (A + (periodA d : ℤ))).card : ℝ) = (V d A).card := by
      rw [fractionCount V hd, h, fractionCount V hd]
    exact Nat.cast_injective (R := ℝ) hh
  · intro h A
    unfold fraction
    rw [show (V d (A + (periodA d : ℤ))).card = (V d A).card from h A]

theorem local_iff (N : Conductor) :
    JOPLocalDensity N ↔
      ∃ V : Cover,
        ((∀ d, 0 < d → ∀ A, V d A ⊆ range (6^10*d^2)) ∧
         (∀ e, primitive e → e.1 ≠ 0 ∧ e.2 ≠ 0 →
            (e.2 % ((6^10*(quotient N e)^2 : ℕ) : ℤ)).toNat ∈ V (quotient N e) e.1) ∧
         (∀ d, 0 < d → ∀ A, (V d (A + ((6^10*d : ℕ) : ℤ))).card = (V d A).card)) ∧
        ∀ η : ℝ, 0 < η → η < 1 → Summable (summand V η) := by
  simp only [JOPLocalDensity, Covers, primitive_iff, density_iff]
  constructor
  · rintro ⟨V,⟨h₁,h₂,h₃⟩,h₄⟩
    exact ⟨V,⟨h₁,h₂,fun d hd => (period_iff V hd).mp (h₃ d hd)⟩,h₄⟩
  · rintro ⟨V,⟨h₁,h₂,h₃⟩,h₄⟩
    exact ⟨V,⟨h₁,h₂,fun d hd => (period_iff V hd).mpr (h₃ d hd)⟩,h₄⟩

def bounded (S : Set (ℤ × ℤ)) (v : ℝ) : Prop := S.Finite ∧ (S.ncard : ℝ) ≤ v

theorem exceptional_iff (N : Conductor) :
    JOPHeightTail N ↔
    ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X →
      (∀ Y : ℝ, 0 < Y →
        bounded {e | primitive e ∧ ((N e).val : ℝ) < X ∧ (e.1 ≠ 0 ∧ e.2 ≠ 0) ∧
          Y < (H e : ℝ) / (N e).val} (K * X ^ (5/6+η) * Y ^ (-(1/6 : ℝ)))) ∧
      bounded {e | primitive e ∧ ((N e).val : ℝ) < X ∧ (e.1 = 0 ∨ e.2 = 0)}
        (K * X ^ (1/2+η)) := by
  simp only [JOPHeightTail, count_iff, bounded, primitive_iff, height_cast, OffAxis,
    not_and_or, not_not, conductor, nVal]

/-- Direct ordering by an integer invariant, using the real threshold X. -/
def classes (p : (ℤ × ℤ) → ℕ) (X : ℝ) : Set (ℤ × ℤ) :=
  {e | primitive e ∧ (p e : ℝ) < X}

def high (p : (ℤ × ℤ) → ℕ) (r : Rank) (X : ℝ) (R : ℕ) :=
  {e | e ∈ classes p X ∧ R ≤ r e}

def momentBound (p : (ℤ × ℤ) → ℕ) (r : Rank) (c : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 3 ≤ X →
    ∃ h : (classes p X).Finite,
      X ^ (-(5/6 : ℝ)) * (∑ e ∈ h.toFinset, exp (c * r e * log (2 + r e))) ≤ K

def tailBound (p : (ℤ × ℤ) → ℕ) (r : Rank) (f : ℝ → ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 3 ≤ X → (classes p X).Finite ∧ ∀ R : ℕ, 2 ≤ R →
    X ^ (-(5/6 : ℝ)) * ((high p r X R).ncard : ℝ) ≤ K * f X R

lemma classes_eq {p : (ℤ × ℤ) → ℕ} {P : Model → ℝ}
    (hp : ∀ e, (p e : ℝ) = P e) : classes p = family P := by
  funext X
  ext e
  simp only [classes, family, primitive_iff, hp]

lemma standard_moment {p : (ℤ × ℤ) → ℕ} {P : Model → ℝ} {r : Rank} {c : ℝ}
    (hp : ∀ e, (p e : ℝ) = P e) (h : ExponentialMoment P r c) : momentBound p r c := by
  rw [momentBound,classes_eq hp]
  exact h

lemma standard_tail {p : (ℤ × ℤ) → ℕ} {P : Model → ℝ} {r : Rank} {a : ℝ}
    (hp : ∀ e, (p e : ℝ) = P e) (h : Tail P r a) :
    tailBound p r (fun _ R => exp (-a * ((R : ℝ)*log R))) := by
  simp only [tailBound, high, classes_eq hp]
  exact h

theorem by_height {N : Conductor} {r : Rank} (h : Formula N r) :
    (∀ ε : ℝ, 0 < ε →
      tailBound H r (fun _ R => exp (-(1/4-ε) * ((R : ℝ)*log R)))) ∧
    (∀ c : ℝ, 0 < c → c < 1/4 → momentBound H r c) := by
  have h₀ := (formula_iff N r).mp h
  exact ⟨fun _ hε => standard_tail height_cast (heightTail h₀ hε),
         fun _ hc ha => standard_moment height_cast (heightMoment h₀ hc ha)⟩

theorem by_conductor {N : Conductor} {r : Rank} (h : Formula N r)
    (ht : JOPHeightTail N) (hl : JOPLocalDensity N) :
    (∀ ε : ℝ, 0 < ε →
      tailBound (fun e => (N e).val) r (fun X R =>
        exp (-(1/4-ε) * ((R : ℝ)*log R)) + X ^ (-(1/18 : ℝ)+ε))) ∧
    (∀ ε : ℝ, 0 < ε →
      tailBound (fun e => (N e).val) r (fun _ R => exp (-(1/9-ε) * ((R : ℝ)*log R)))) ∧
    (∀ c : ℝ, 0 < c → c < 1/9 → momentBound (fun e => (N e).val) r c) := by
  have h₀ := (formula_iff N r).mp h
  have hp (e : Model) : ((N e).val : ℝ) = conductor N e := rfl
  refine ⟨?_,fun _ hε => standard_tail hp (conductorTail h₀ ht hl hε),
    fun _ hc ha => standard_moment hp (conductorMoment h₀ ht hl hc ha)⟩
  intro ε hε
  simp only [tailBound,high,classes_eq hp]
  exact conductorMixed h₀ ht hl hε

theorem rank_equality {N : Conductor} {r a : Rank} (h : Formula N r)
    (hw : ∀ e, primitive e → a e = r e) : Formula N a :=
  (formula_iff N a).mpr
    (WeakBSD.transfer (r := r) (fun e he => hw e ((primitive_iff e).mpr he))
      ((formula_iff N r).mp h))

/-- The signed argument also covers the negative end of the central arc. -/
theorem periodic_orthogonality {L J s : ℕ} (hj : 0 < J) (hL : 32*J ≤ L)
    (hs : 0 < s) (hl : s ≤ J) (hd : s ∣ L) {f : ℤ → ℂ} (hf : Function.Periodic f (s : ℤ)) :
    ∑ t ∈ range L, (weight L J t : ℂ) * f t =
      2 * L / (modes L J : ℂ) * ((∑ t ∈ range L, f t) / L) := by
  have h₀ : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have h : Function.Periodic (fun n : ℕ => f n) s := by
    intro i
    simp only [Nat.cast_add, hf _]
  rw [reproduce hj hL hs hl hd h]
  field_simp


/-- Full periods written directly in integer representatives. -/
theorem legendre_period {p D : ℕ} (hp : p.Prime) (ho : 2 < p) (hd : ¬p ∣ D)
    (A B : ℤ) :
    (∀ t : ℤ, |lambda p A t| ≤ 2) ∧
    ∑ t ∈ range p, lambda p A (B + D * (t : ℤ)) = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  simp only [legendre_row]
  refine ⟨fun _ => lamBound hp ho _ _, ?_⟩
  have h := progressionZero ho hd (dvd_refl p) A B
  rw [mean, div_eq_zero_iff] at h
  exact h.resolve_right (by exact_mod_cast hp.ne_zero)

/-- The squared modulus in the paper, with frequency count given by integer division. -/
def fejer (L J : ℕ) (t : ℤ) : ℝ :=
  let m := L / (8*J)
  2 * ‖∑ a ∈ range m, Complex.exp (2 * Real.pi * Complex.I * a * t / L)‖ ^ 2 / (m : ℝ)^2

lemma fejer_eq (L J : ℕ) : fejer L J = weight L J := by
  funext t
  have he : ∑ a ∈ range (L / (8*J)), Complex.exp (2 * Real.pi * Complex.I * a * t / L) =
      partialWave L J t := by
    refine sum_congr rfl fun a _ => ?_
    rw [phase]
    congr 1
    push_cast
    ring
  simp only [fejer, he, weight, modes]
  ring

theorem fejer_kernel {L J : ℕ} (hj : 0 < J) (hL : 32*J ≤ L) :
    (∀ t, 0 ≤ fejer L J t) ∧ Function.Periodic (fejer L J) (L : ℤ) ∧
    (∀ t : ℤ, |t| ≤ J → 1 ≤ fejer L J t) ∧
    (∑ t ∈ range L, fejer L J t = 2 * (L : ℝ) / ((L/(8*J) : ℕ) : ℝ)) ∧
    (∑ t ∈ range L, fejer L J t ≤ 32 * J) ∧
    ∀ s : ℕ, 0 < s → s ≤ J → s ∣ L → ∀ f : ℤ → ℂ, Function.Periodic f (s : ℤ) →
      ∑ t ∈ range L, (fejer L J t : ℂ) * f t =
        (∑ t ∈ range L, fejer L J t : ℝ) * ((∑ t ∈ range L, f t) / (L : ℂ)) := by
  rw [fejer_eq, weightMass hj hL]
  refine ⟨weightNonneg L J, weightPeriodic (by omega) J, fun _ => weightMajor hj hL,
    rfl, massBound hj hL, ?_⟩
  intro s hs hle hd f hf
  push_cast
  exact periodic_orthogonality hj hL hs hle hd hf

end
end Tails.Standard
