/-
Algebraic comparison of the three squared chord lengths in two interlaced
regular polygons. The proof uses only scalar inequalities. The parameters
x,y below are the real parts of two unit complex numbers.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Fishburn.Sharp

/-- Minimum distance count conjectured in the paper at grid order N. -/
def target (N : ℕ) := (3*N)/2 - 1

noncomputable def outer (x : ℝ) := 2 * (1 - x)
noncomputable def inner (r x : ℝ) := 2 * r^2 * (1 - x)
noncomputable def cross (r y : ℝ) := 1 + r^2 - 2*r*y

/-- The real projections of the two products with relative signs are
xy ± u. Knowing that both are at most k gives this inequality. -/
theorem spacing {x y u k : ℝ}
    (h1 : x*y+u ≤ k) (h2 : x*y-u ≤ k)
    (hu : u^2 = (1-x^2)*(1-y^2)) :
    (1-k^2)*(1-y^2) ≤ (x-k*y)^2 := by
  have h := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  linarith

theorem gap_between {c x y : ℝ} (hc : 1/2 < c) (hc1 : c < 1)
    (hy : -c ≤ y) (hy1 : y ≤ c) (hxy : y < x)
    (hSq : (1-c^2)*(1-y^2) ≤ (x-c*y)^2) :
    (1-c)*(1+c-y) ≤ x-y := by
  have h : (1-c^2)^2 ≤ (x-c*y)^2 := by
    have cy := mul_nonneg (sub_nonneg.2 hy1) (show 0 ≤ c+y by linarith)
    have c0 : 0 ≤ 1-c^2 := by nlinarith
    linarith [mul_nonneg c0 cy]
  have lb : -(1-c^2) < x-c*y := by
    linarith [mul_nonneg (sub_nonneg.2 hc1.le) (show 0 ≤ c+y by linarith)]
  by_contra! hlt
  have ub : x-c*y < 1-c^2 := by linarith
  linarith [mul_pos (sub_pos.2 lb) (sub_pos.2 ub)]

theorem gap_within {c x y : ℝ} (hc : 1/2 < c) (hc1 : c < 1)
    (hy : -c ≤ y) (hy1 : y ≤ 2*c^2-1) (hxy : y < x)
    (hSq : (1-(2*c^2-1)^2)*(1-y^2) ≤ (x-(2*c^2-1)*y)^2) :
    (1-c^2)*(1-y) ≤ x-y := by
  have c0 : 0 ≤ 1-c^2 := by nlinarith
  have dd : 2*c^2-1 ≤ 2*c-1 := by nlinarith
  have cy := mul_nonneg (show 0 ≤ c-y by linarith) (show 0 ≤ c+y by linarith)
  have h : (2*c*(1-c^2))^2 ≤ (x-(2*c^2-1)*y)^2 := by
    linarith [mul_nonneg (mul_nonneg (sq_nonneg (2*c)) c0) cy]
  have lb : -(2*c*(1-c^2)) < x-(2*c^2-1)*y := by
    linarith [mul_nonneg c0 (show 0 ≤ c+y by linarith)]
  by_contra! hlt
  have ub : x-(2*c^2-1)*y < 2*c*(1-c^2) := by
    linarith [mul_nonneg c0 (show 0 ≤ 2*c-1-y by linarith)]
  linarith [mul_pos (sub_pos.2 lb) (sub_pos.2 ub)]

theorem no_outer_inner {c r x y : ℝ} (hc : 1/2 < c) (hr : c < r)
    (hr1 : r < 1) (hy : y < 1)
    (gap : y < x → (1-c^2)*(1-y) ≤ x-y) : outer x ≠ inner r y := by
  intro e
  unfold outer inner at e
  have lo := mul_pos (show 0 < 1-r^2 by nlinarith) (sub_pos.2 hy)
  have hi := mul_pos (show 0 < r^2-c^2 by nlinarith) (sub_pos.2 hy)
  linarith [gap (by linarith)]

theorem no_outer_cross {c r x y : ℝ} (hc : 1/2 < c) (hr : c < r)
    (hr1 : r < 1) (hy : y ≤ c)
    (gap : y < x → (1-c)*(1+c-y) ≤ x-y) : outer x ≠ cross r y := by
  intro e
  unfold outer cross at e
  have lo := mul_pos (sub_pos.2 hr1) (show 0 < 1+r-2*y by linarith)
  have hi := mul_pos (sub_pos.2 hr) (show 0 < 1+c-y by linarith)
  have hi' := mul_pos (sub_pos.2 hr1) (show 0 < 2*(1+c-y)-(1+r-2*y) by linarith)
  linarith [gap (by linarith)]

theorem no_inner_cross {c r x y : ℝ} (hc : 1/2 < c) (hr : c < r)
    (hr1 : r < 1) (hx : x < 1)
    (gap : x < y → (1-c)*(1+c-x) ≤ y-x) : inner r x ≠ cross r y := by
  intro e
  unfold inner cross at e
  have r0 : 0 < r := by linarith
  have hx' := mul_pos r0 (sub_pos.2 hx)
  have lo := mul_pos (sub_pos.2 hr1) (show 0 < 1+r-2*r*x by linarith)
  have lt : x < y := by
    by_contra! hy
    linarith [mul_nonneg r0.le (sub_nonneg.2 hy)]
  have hi : (1-r)*(1+c-x) ≤ y-x := by
    linarith [gap lt, mul_pos (sub_pos.2 hr) (show 0 < 1+c-x by linarith)]
  have hi' := mul_pos (sub_pos.2 hr1) (show 0 < 2*r*(1+c-x)-(1+r-2*r*x) by nlinarith)
  linarith [mul_le_mul_of_nonneg_left hi r0.le]

/-- Choose the radius where the single allowed equality occurs. -/
theorem even_radius {c : ℝ} (hc : 1/2 < c) (hc1 : c < 1) :
    ∃ r : ℝ, c < r ∧ r < 1 ∧ inner r (-1) = cross r (-c) := by
  have sq := Real.sq_sqrt (show 0 ≤ c^2 + 3 by positivity)
  have nn := Real.sqrt_nonneg (c^2+3)
  refine ⟨(c+Real.sqrt (c^2+3))/3, ?_, ?_, ?_⟩
  · by_contra! h
    have v := mul_nonneg (show 0 ≤ 2*c-Real.sqrt (c^2+3) by linarith)
      (show 0 ≤ 2*c+Real.sqrt (c^2+3) by linarith)
    nlinarith
  · by_contra! h
    have v := mul_nonneg (show 0 ≤ Real.sqrt (c^2+3)-(3-c) by linarith)
      (show 0 ≤ Real.sqrt (c^2+3)+(3-c) by linarith)
    linarith
  · unfold inner cross
    linarith

theorem odd_radius {c : ℝ} (hc : 1/2 < c) (hc1 : c < 1) :
    ∃ r : ℝ, c < r ∧ r < 1 ∧ outer (-c) = cross r (-1) := by
  have sq := Real.sq_sqrt (show 0 ≤ 2*(1+c) by linarith)
  have nn := Real.sqrt_nonneg (2*(1+c))
  refine ⟨Real.sqrt (2*(1+c))-1, ?_, ?_, ?_⟩
  · by_contra! h
    have v := mul_nonneg (show 0 ≤ 1+c-Real.sqrt (2*(1+c)) by linarith)
      (show 0 ≤ 1+c+Real.sqrt (2*(1+c)) by linarith)
    nlinarith
  · by_contra! h
    nlinarith
  · unfold outer cross
    linarith

end Fishburn.Sharp
