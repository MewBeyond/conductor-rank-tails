import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

open Finset

namespace Tails

/-- Quantifying over arbitrary finite subsets makes every intermediate
count meaningful before finiteness of the ambient family is known. -/
def Count {α : Type*} (P : α → Prop) (b : ℝ) : Prop :=
  ∀ s : Finset α, (∀ e ∈ s, P e) → (s.card : ℝ) ≤ b

namespace Count

variable {α β : Type*} {P Q R : α → Prop} {b c : ℝ}

theorem restrict (h : Count P b) (f : ∀ e, Q e → P e) : Count Q b :=
  fun s hs => h s fun e he => f e (hs e he)

theorem enlarge (h : Count P b) (hb : b ≤ c) : Count P c :=
  fun s hs => (h s hs).trans hb

theorem none (hb : 0 ≤ b) (h : ∀ e, ¬P e) : Count P b := by
  intro s hs
  have he : s = ∅ := eq_empty_of_forall_notMem fun e he => h e (hs e he)
  rwa [he, card_empty, Nat.cast_zero]

theorem split (hp : Count P b) (hq : Count Q c) (hr : ∀ e, R e → P e ∨ Q e) :
    Count R (b+c) := by
  classical
  intro s hs
  have e := sum_filter_add_sum_filter_not s P (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at e
  have h₁ := hp (s.filter P) fun _ h => (mem_filter.mp h).2
  have h₂ := hq (s.filter (fun a => ¬P a)) fun a h =>
    (hr a (hs a (mem_filter.mp h).1)).resolve_left (mem_filter.mp h).2
  rw [← e]
  exact add_le_add h₁ h₂

theorem fibers (key : α → β) (T : Finset β) (f : β → ℝ)
    (maps : ∀ a, P a → key a ∈ T)
    (hf : ∀ i ∈ T, Count (fun a => P a ∧ key a = i) (f i)) :
    Count P (∑ i ∈ T, f i) := by
  classical
  intro s hs
  have hmap : ∀ a ∈ s, key a ∈ T := fun a ha => maps a (hs a ha)
  have hh := sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at hh
  rw [← hh]
  refine sum_le_sum fun i hi => hf i hi _ fun a h => ?_
  exact ⟨hs a (mem_filter.mp h).1, (mem_filter.mp h).2⟩

theorem constant (key : α → β) (T : Finset β)
    (maps : ∀ a, P a → key a ∈ T)
    (hf : ∀ i ∈ T, Count (fun a => P a ∧ key a = i) b) :
    Count P (T.card * b) := by
  simpa only [sum_const, nsmul_eq_mul] using fibers key T (fun _ => b) maps hf

theorem finite (h : Count P b) : {a | P a}.Finite := by
  by_contra hn
  obtain ⟨m,hm⟩ := exists_nat_gt b
  obtain ⟨t,ht,hc⟩ := Set.Infinite.exists_subset_card_eq hn m
  have := h t fun _ he => ht he
  rw [hc] at this
  exact hm.not_ge this

theorem ncard (h : Count P b) : ({a | P a}.ncard : ℝ) ≤ b := by
  rw [Set.ncard_eq_toFinset_card _ h.finite]
  exact h _ fun _ he => h.finite.mem_toFinset.mp he

end Count

noncomputable def window (M : ℝ) := Icc (-(⌊M⌋₊ : ℤ)) (⌊M⌋₊ : ℤ)

lemma windowMem {M : ℝ} {A : ℤ} (h : |(A : ℝ)| ≤ M) : A ∈ window M := by
  have hf : A.natAbs ≤ ⌊M⌋₊ := Nat.le_floor (by simpa)
  rw [window, mem_Icc]
  omega

lemma windowSize (M : ℝ) : (window M).card = 2 * ⌊M⌋₊ + 1 := by
  rw [window, Int.card_Icc]
  omega

lemma windowBound {M : ℝ} (h : 1 ≤ M) : ((window M).card : ℝ) ≤ 3 * M := by
  rw [windowSize]
  push_cast
  linarith [Nat.floor_le (show 0 ≤ M by linarith)]

end Tails
