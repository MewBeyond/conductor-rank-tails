import Tails.Periods
import Tails.Blocks

open Finset Real

namespace Tails

variable {N : Conductor} {r : Rank} {V : Cover} {η K x q : ℝ} {d R : ℕ}

lemma sideOne (hx : log 3 ≤ x) (hq : 0 ≤ q) : 1 ≤ side x q :=
  one_le_exp_iff.mpr (by have := xPos hx; positivity)

lemma periodSide (hq : 0 ≤ q) (hu : 3*q ≤ x) (hd : Within q d) :
    (periodA d : ℝ) ≤ factor * side x q :=
  (periodARange hd).2.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith : q ≤ (x+q)/3)) factorPos.le)

lemma densityWindow (hv : Covers N V) (hx : log 3 ≤ x) (hq : 0 ≤ q)
    (hu : 3*q ≤ x) (hd : Within q d) :
    ∑ a ∈ window (side x q), fraction V d a ≤
      (factor+3) * side x q * density V d := by
  have h := sideOne hx hq
  refine (windowPeriodic (periodAPos hd.1) (hv.2.2 d hd.1)
    (fractionNonneg V d) (zero_le_one.trans h)).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [h,periodSide hq hu hd])
    (densityNonneg V d)

/-- All sign and residue classes, with their actual integer period lengths. -/
theorem rowCost (hv : Covers N V) (hi : IndexEstimate N r η (log factor) logBudget K)
    (hk : 0 < K) (hx : log 3 ≤ x) (hq : 0 ≤ q) (hu : 3*q ≤ x)
    (hd : Within q d) (R : ℕ) (A : ℤ) :
    Count (fun e => (Strip N r x q R e ∧ excess N e = d) ∧ e.1 = A)
      ((V d A).card * (2 * (K * widthIndex x q d * stepRate η x q R))) := by
  apply Count.constant (fun e => residue d e.2) (V d A)
  · rintro e ⟨⟨hs,he⟩,ha⟩
    rw [← ha, ← he]
    exact hv.2.1 e hs.1.1.1 hs.2.1
  intro b _
  rw [show (2 : ℝ) = ((univ : Finset Bool).card : ℝ) by simp]
  apply Count.constant sideSign univ (fun _ _ => mem_univ _)
  intro σ _
  apply countLine hi hk hx hq hu (periodBPos hd.1) (modulusLog hx hu hd)
    (indexLower x hd) (indexUpper hq hx hd)
  · rintro e ⟨⟨⟨⟨hs,_⟩,_⟩,_⟩,_⟩
    exact shellEligible hs.1
  · rintro e f ⟨⟨⟨⟨he,hde⟩,ha⟩,hb⟩,hs⟩ ⟨⟨⟨⟨hf,hdf⟩,ha'⟩,hb'⟩,hs'⟩
    have heq := ha.trans ha'.symm
    exact ⟨heq,residueDiff hd.1 (hb.trans hb'.symm),
      stripWidth he hf hde hdf heq (hs.trans hs'.symm)⟩

noncomputable def rowConstant (K : ℝ) := 2 * K * (factor+1) * (factor+3)

lemma rowConstantPos (h : 0 < K) : 0 < rowConstant K := by
  have := factorPos
  unfold rowConstant
  positivity

theorem budget (hv : Covers N V) (hi : IndexEstimate N r η (log factor) logBudget K)
    (hk : 0 < K) (hx : log 3 ≤ x) (hq : 0 ≤ q) (hu : 3*q ≤ x)
    (hd : Within q d) (R : ℕ) :
    Count (fun e => Strip N r x q R e ∧ excess N e = d)
      (rowConstant K * sizeFactor x * exp (-q/6) * stepRate η x q R *
        (d * density V d)) := by
  let J := widthIndex x q d
  let M := side x q
  let U := stepRate η x q R
  let f := fun A => ((V d A).card : ℝ) * (2 * (K * J * U))
  have hmaps (e : Model) (h : Strip N r x q R e ∧ excess N e = d) : e.1 ∈ window M := by
    obtain ⟨_, _, hbox, _⟩ := h.1
    exact windowMem (heightA hbox)
  apply (Count.fibers Prod.fst (window M) f hmaps
    (fun A _ => rowCost hv hi hk hx hq hu hd R A)).enlarge
  have hf : 0 < U := stepRatePos _ _ _ _
  have hm : 1 ≤ M := sideOne hx hq
  have hn : 0 ≤ ∑ A ∈ window M, fraction V d A := sum_nonneg fun _ _ => fractionNonneg _ _ _
  have hc := factorPos
  have hw := widthPos x q hd.1
  calc
    _ = 2*K*U * ((periodB d : ℝ)*J) * ∑ A ∈ window M, fraction V d A := by
      rw [mul_sum]
      refine sum_congr rfl fun A _ => ?_
      unfold f
      rw [fractionCount V hd.1]
      ring
    _ ≤ 2*K*U * ((factor+1)*width x q d) * ((factor+3)*M*density V d) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (periodCost hu hd) (by positivity))
        (densityWindow hv hx hq hu hd) hn (by positivity)
    _ = _ := by
      have hprod : M * width x q d = sizeFactor x * exp (-q/6) * d := widthProduct _ _ _
      calc
        _ = rowConstant K * (M * width x q d) * U * density V d := by unfold rowConstant; ring
        _ = _ := by rw [hprod]; unfold U; ring

end Tails
