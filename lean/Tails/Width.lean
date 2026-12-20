import Tails.Strip

open Real

namespace Tails

variable {N : Conductor} {r : Rank} {R d : ℕ} {x q : ℝ} {e f : Model}

lemma sameA (hA : e.1 = f.1) :
    27 * |(f.2 : ℝ)-e.2| * |(f.2 : ℝ)+e.2| ≤ |(form f : ℝ)| + |(form e : ℝ)| := by
  have h : (form f : ℝ) - form e = 27 * ((f.2 : ℝ)-e.2) * ((f.2 : ℝ)+e.2) := by
    rw [formCast,formCast,hA]
    ring
  have hh := abs_add_le (form f : ℝ) (-(form e : ℝ))
  rw [← sub_eq_add_neg, abs_neg, h,abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 27)] at hh
  exact hh

lemma widthEq (x q : ℝ) (d : ℕ) : width x q d * exp ((x+q)/2) = d * exp x := by
  rw [width, mul_assoc, ← exp_add]
  ring_nf

theorem stripWidth (he : Strip N r x q R e) (hf : Strip N r x q R f)
    (hde : excess N e = d) (hdf : excess N f = d)
    (hA : e.1 = f.1) (hsg : sideSign e = sideSign f) :
    (f.2 : ℝ) - e.2 ≤ width x q d := by
  rcases le_or_gt (exp q) (d : ℝ) with h | h
  · have ht : exp ((x+q)/2) = exp q * exp ((x-q)/2) := by rw [← exp_add]; ring_nf
    apply (heightSpan he.2.2.1 hf.2.2.1).trans
    rw [ht, width]
    exact mul_le_mul_of_nonneg_right h (exp_pos _).le
  · have ha := (stripLowerB he hde h).trans (signSum hsg)
    have hb := mul_le_mul_of_nonneg_left ha
      (by positivity : 0 ≤ 27 * |(f.2 : ℝ) - e.2|)
    have hh : |(f.2 : ℝ) - e.2| * exp ((x+q)/2) ≤ d * exp x := by
      linarith only [hb, sameA hA, stripDiscriminant he hde, stripDiscriminant hf hdf,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (exp_pos x).le]
    refine (le_abs_self _).trans ?_
    apply (mul_le_mul_iff_left₀ (exp_pos ((x+q)/2))).mp
    rw [widthEq]
    exact hh

lemma widthProduct (x q : ℝ) (d : ℕ) :
    side x q * width x q d = sizeFactor x * exp (-q/6) * d := by
  rw [side,width,sizeFactor,mul_left_comm,← exp_add,← exp_add]
  ring_nf

end Tails
