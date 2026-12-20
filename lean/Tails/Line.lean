import Tails.Progression
import Tails.Count

open Finset Real

namespace Tails

noncomputable def capacity (W : ℝ) (D : ℕ) : ℕ := ⌊W / D⌋₊ + 1

def lineIndex (B : ℤ) (D : ℕ) (e : Model) := ((e.2 - B) / (D : ℤ)).toNat

variable {N : Conductor} {r : Rank} {δ G M K x q W : ℝ} {D R : ℕ}

lemma capacityPos (W : ℝ) (D : ℕ) : 0 < capacity W D := Nat.succ_pos _

lemma capacityLower (W : ℝ) (D : ℕ) : W / D ≤ (capacity W D : ℝ) := by
  simpa only [capacity, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (W / D)).le

lemma capacityUpper (hW : 0 ≤ W) (D : ℕ) : (capacity W D : ℝ) ≤ W / D + 1 := by
  rw [capacity, Nat.cast_add, Nat.cast_one]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

lemma indexExact (hD : 0 < D) {B : ℤ} {e : Model}
    (hm : B ≤ e.2) (hd : (D : ℤ) ∣ e.2 - B) :
    point B D (lineIndex B D e) = e.2 := by
  rw [point, lineIndex, Int.toNat_of_nonneg (Int.ediv_nonneg (sub_nonneg.mpr hm)
    (by positivity)), Int.mul_ediv_cancel' hd]
  omega

lemma indexBound (hD : 0 < D) {B : ℤ} {e : Model}
    (he : point B D (lineIndex B D e) = e.2) (hw : (e.2 : ℝ) - B ≤ W) :
    lineIndex B D e ≤ capacity W D := by
  have he' : (B : ℝ) + D * (lineIndex B D e : ℝ) = e.2 := by
    unfold point at he
    exact_mod_cast he
  have h : (lineIndex B D e : ℝ) ≤ W / D := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [he',hw]
  exact Nat.cast_le.mp (h.trans (capacityLower W D))

/-- A single permitted residue and one sign, or the entire height row. -/
theorem countLine (H : IndexEstimate N r δ G M K) (hK : 0 < K)
    (hx : log 3 ≤ x) (hq : 0 ≤ q) (hu : 3*q ≤ x) (hD : 0 < D)
    (hd : log D ≤ M*x) (hj : (x-3*q)/2-G ≤ log (capacity W D))
    (hj' : log (capacity W D) ≤ 2*x)
    {P : Model → Prop} (he : ∀ e, P e → Eligible N r x R e)
    (hline : ∀ e f, P e → P f →
      e.1 = f.1 ∧ (D : ℤ) ∣ f.2 - e.2 ∧ (f.2 : ℝ) - e.2 ≤ W) :
    Count P (K * capacity W D * stepRate δ x q R) := by
  intro s hs
  rcases s.eq_empty_or_nonempty with emp | hn
  · rw [emp,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (stepRatePos _ _ _ _).le
  obtain ⟨a,ha,hmin⟩ := exists_min_image s Prod.snd hn
  let i := lineIndex a.2 D
  have hi (e) (h : e ∈ s) : (a.1, point a.2 D (i e)) = e := by
    obtain ⟨h₁,h₂,_⟩ := hline a e (hs a ha) (hs e h)
    exact Prod.ext h₁ (indexExact hD (hmin e h) h₂)
  have hinj : Set.InjOn i s := by
    intro e h f h' hif
    exact (hi e h).symm.trans ((congrArg (fun t => (a.1, point a.2 D t)) hif).trans (hi f h'))
  rw [← card_image_of_injOn hinj]
  apply H x q hx hq hu D _ R hD hd (capacityPos W D) hj hj' a.1 a.2
  · intro t ht
    obtain ⟨e,h,rfl⟩ := mem_image.mp ht
    exact indexBound hD (congrArg Prod.snd (hi e h)) (hline a e (hs a ha) (hs e h)).2.2
  · intro t ht
    obtain ⟨e,h,rfl⟩ := mem_image.mp ht
    rw [hi e h]
    exact he e (hs e h)

end Tails
