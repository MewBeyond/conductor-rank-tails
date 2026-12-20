import Tails.Local

open Finset Real

namespace Tails

variable {P : ℕ} {f : ℤ → ℝ}

lemma blockStep (hp : Function.Periodic f (P : ℤ)) (a : ℤ) :
    (∑ i ∈ range P, f (a + 1 + i)) = ∑ i ∈ range P, f (a + i) := by
  have e := sum_range_succ' (fun i : ℕ => f (a + i)) P
  rw [sum_range_succ] at e
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, hp a] at e
  have he := add_right_cancel e
  refine Eq.trans ?_ he.symm
  exact sum_congr rfl fun i _ => by rw [show a+1+i = a+((i : ℤ)+1) by omega]

lemma blockShift (hp : Function.Periodic f (P : ℤ)) (a : ℤ) :
    (∑ i ∈ range P, f (a + i)) = ∑ i ∈ range P, f i := by
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih => exact (blockStep hp n).trans ih
  | pred n ih =>
    have e := blockStep hp (-(n : ℤ)-1)
    rw [sub_add_cancel] at e
    exact e.symm.trans ih

lemma blocks (hP : 0 < P) (hp : Function.Periodic f (P : ℤ)) (a : ℤ) (n : ℕ) :
    (∑ i ∈ range (n*P), f (a + i)) = ((n*P : ℕ) : ℝ) * mean P (fun i => f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp only [Nat.cast_add, ← add_assoc a]
    rw [blockShift hp, add_mul, mean, mul_div_cancel₀ _ (by exact_mod_cast hP.ne')]

lemma windowSum (M : ℝ) (f : ℤ → ℝ) :
    (∑ a ∈ window M, f a) =
      ∑ j ∈ range (2*⌊M⌋₊+1), f (-(⌊M⌋₊ : ℤ) + j) := by
  symm
  refine sum_bij (fun j _ => -(⌊M⌋₊ : ℤ) + j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    rw [mem_range] at hj
    rw [window, mem_Icc]
    dsimp only
    omega
  · intro i _ j _ h
    dsimp only at h
    omega
  · intro a ha
    rw [window, mem_Icc] at ha
    refine ⟨(a + ⌊M⌋₊).toNat, mem_range.mpr ?_, ?_⟩
    · omega
    · dsimp only
      omega

theorem windowPeriodic (hP : 0 < P) (hp : Function.Periodic f (P : ℤ))
    (hf : ∀ a, 0 ≤ f a) {M : ℝ} (hM : 0 ≤ M) :
    ∑ a ∈ window M, f a ≤ (2*M+1+P) * mean P (fun i => f i) := by
  let n := 2*⌊M⌋₊+1
  let k := n / P + 1
  have hlo : n ≤ k*P := by
    simpa only [k, Nat.add_mul, one_mul] using (Nat.lt_div_mul_add (a := n) hP).le
  have hhi : k * P ≤ n + P := by
    rw [show k = n/P + 1 by rfl, Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hh : ((k * P : ℕ) : ℝ) ≤ 2*M+1+P := by
    have hcast : ((k*P : ℕ) : ℝ) ≤ ((n+P : ℕ) : ℝ) := Nat.cast_le.mpr hhi
    unfold n at hcast
    push_cast at hcast ⊢
    linarith only [hcast, Nat.floor_le hM]
  rw [windowSum]
  apply le_trans (b := ∑ i ∈ range (k*P), f (-(⌊M⌋₊ : ℤ) + i))
  · exact sum_le_sum_of_subset_of_nonneg (range_mono hlo) (fun _ _ _ => hf _)
  rw [blocks hP hp]
  exact mul_le_mul_of_nonneg_right hh (meanNonneg fun _ => hf _)

end Tails
