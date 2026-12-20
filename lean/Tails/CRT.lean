import Tails.Period
import Tails.Rows

open Finset

namespace Tails

variable {p D Q L : ℕ} {a b : ℤ}

lemma modUnit {p m : ℕ} (hn : ¬p ∣ m) : (m : ZMod p) ≠ 0 :=
  mt (ZMod.natCast_eq_zero_iff m p).mp hn

/-- Averaging over shifts by Q keeps all other primes fixed. -/
theorem shiftedRow [Fact p.Prime] (hd : ¬p ∣ D) (hq : ¬p ∣ Q)
    (a b : ℤ) (t : ℕ) (H : ℝ → ℝ) :
    ∑ v : ZMod p, H (lam p a (point b D (t + Q * v.val))) =
      ∑ v : ZMod p, H (row p a v) := by
  let e := (Equiv.mulLeft₀ ((D : ZMod p) * Q)
    (mul_ne_zero (modUnit hd) (modUnit hq))).trans
    (Equiv.addLeft ((b : ZMod p) + D * t))
  refine Eq.trans ?_ (Equiv.sum_comp e (fun v => H (row p a v)))
  refine sum_congr rfl fun v _ => ?_
  rw [lamEq]
  congr 2
  simp [e, point]
  ring

theorem splitAverage [Fact p.Prime] (hd : ¬p ∣ D) (hq : ¬p ∣ Q)
    (hl : p ∣ L) (hl' : Q ∣ L) (a b : ℤ) (H : ℝ → ℝ)
    {g : ℕ → ℝ} (hg : Function.Periodic g Q) :
    mean L (fun i => H (lam p a (point b D i)) * g i) =
      ((∑ v : ZMod p, H (row p a v)) / p) * mean L g := by
  let f := fun i => H (lam p a (point b D i)) * g i
  have hper : Function.Periodic f L := by
    intro i
    unfold f
    have hf := largerPeriod (lamPeriodic (Fact.out : p.Prime) a b D) hl i
    rw [hf, largerPeriod hg hl' i]
  have hshift (i : ℕ) :
      ∑ v : ZMod p, f (i + Q * v.val) = (∑ v : ZMod p, H (row p a v)) * g i := by
    rw [← shiftedRow hd hq a b i H, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    dsimp only [f]
    rw [largerPeriod hg (dvd_mul_right Q v.val) i]
  change mean L f = _
  apply mul_left_cancel₀ (show (p : ℝ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  calc
    _ = ∑ _v : ZMod p, mean L f := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    _ = ∑ v : ZMod p, mean L (fun i => f (i + Q * v.val)) :=
      sum_congr rfl fun v _ => (meanShift hper _).symm
    _ = mean L (fun i => ∑ v : ZMod p, f (i + Q * v.val)) :=
      (meanSum univ (fun (v : ZMod p) i => f (i + Q * v.val))).symm
    _ = _ := by
      simp_rw [hshift]
      rw [meanScale, ← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]

theorem crtIndependent (a b : ℤ) (hL : 0 < L) (S : Finset ℕ)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬p ∣ D)
    (hprod : (∏ p ∈ S, p) ∣ L) (H : ℕ → ℝ → ℝ) :
    mean L (fun i => ∏ p ∈ S, H p (lam p a (point b D i))) =
      ∏ p ∈ S, mean L (fun i => H p (lam p a (point b D i))) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty, meanConst hL]
  | @insert p S hp ih =>
    obtain ⟨hpri,hd⟩ := hpr p (mem_insert_self _ _)
    letI : Fact p.Prime := ⟨hpri⟩
    have hs : ∀ q ∈ S, Nat.Prime q ∧ ¬q ∣ D := fun q hq => hpr q (mem_insert_of_mem hq)
    let Q := ∏ q ∈ S, q
    have hq : ¬p ∣ Q := by
      intro hh
      obtain ⟨q,hq,hdiv⟩ := (hpri.prime.dvd_finset_prod_iff (fun q => q)).mp hh
      have he := ((hs q hq).1.eq_one_or_self_of_dvd p hdiv).resolve_left hpri.ne_one
      exact hp (he.symm ▸ hq)
    rw [prod_insert hp] at hprod
    have hdL : p ∣ L := (dvd_mul_right p Q).trans hprod
    have hQL : Q ∣ L := (dvd_mul_left Q p).trans hprod
    let g := fun i => ∏ q ∈ S, H q (lam q a (point b D i))
    have hper : Function.Periodic g Q := by
      intro i
      refine prod_congr rfl fun q hq' => ?_
      have hh : q ∣ Q := dvd_prod_of_mem (fun q => q) hq'
      exact congrArg (H q) (largerPeriod (lamPeriodic (hs q hq').1 a b D) hh i)
    have unit := splitAverage hd hq hdL hQL a b (H p)
      (g := fun _ => 1) (fun _ => rfl)
    simp only [mul_one, meanConst hL] at unit
    simp only [prod_insert hp]
    rw [← ih hs hQL, unit]
    exact splitAverage hd hq hdL hQL a b (H p) hper

theorem progressionZero [Fact p.Prime] (hp : 2 < p) (hd : ¬p ∣ D) (hl : p ∣ L) (a b : ℤ) :
    mean L (fun i => lam p a (point b D i)) = 0 := by
  have hs := splitAverage hd (show ¬p ∣ 1 from (Fact.out : p.Prime).not_dvd_one)
    hl (one_dvd L) a b id (g := fun _ => 1) (fun _ => rfl)
  simpa only [id_eq, mul_one, rowZero hp, zero_div, zero_mul] using hs

end Tails
