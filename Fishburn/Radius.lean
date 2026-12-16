/-
Equality in the three-spectrum bound determines a unique radius. This
file identifies the maximum odd real part as cos(π/N) and computes that
radius in the two parity cases.
-/
module

public import Fishburn.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

open Finset
open scoped Classical Real

namespace Fishburn.Sharp

noncomputable def radius (N : ℕ) : ℝ :=
  let θ := π / (N:ℝ)
  if Even N then (Real.cos θ + Real.sqrt ((Real.cos θ)^2+3))/3
  else 2*Real.cos (θ/2)-1

variable {N : ℕ} {r : ℝ}

theorem angle_min (hn : 0 < N) {z : ℂ} (hz : z ∈ T N) :
    π/(N:ℝ) ≤ |z.arg| := by
  have exp : Complex.exp ((z.arg:ℂ) * Complex.I) = z := by
    have ht := Complex.norm_mul_exp_arg_mul_I z
    rwa [T_unit hn hz,Complex.ofReal_one,one_mul] at ht
  have eq : Complex.exp ((N:ℂ)*((z.arg:ℂ)*Complex.I)) = Complex.exp ((π:ℂ)*Complex.I) := by
    rw [Complex.exp_nat_mul, exp, (mem_T hn).1 hz, Complex.exp_pi_mul_I]
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 eq
  have im : (N:ℝ)*z.arg = π+(k:ℝ)*(2*π) := by
    have h := congrArg Complex.im hk
    simpa [Complex.mul_im,Complex.mul_re] using h
  rw [div_le_iff₀ (by positivity)]
  have pos := Real.pi_pos
  rcases le_or_gt 0 k with h|h
  · have v : (0:ℝ) ≤ k := by exact_mod_cast h
    linarith [mul_nonneg v pos.le, mul_le_mul_of_nonneg_left (le_abs_self z.arg)
      (Nat.cast_nonneg (α := ℝ) N)]
  · have v : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right v pos.le, mul_le_mul_of_nonneg_left (neg_le_abs z.arg)
      (Nat.cast_nonneg (α := ℝ) N)]

theorem Grid.c_eq (g : Grid N) : g.c = Real.cos (π / (N:ℝ)) := by
  have hn := g.pos
  have hθ : |g.v.arg| ≤ π := abs_le.2 ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
  have lt := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hθ (angle_min hn g.hv)
  rw [Real.cos_abs,Complex.cos_arg (unit_ne (T_unit hn g.hv)),T_unit hn g.hv,div_one] at lt
  refine le_antisymm lt ?_
  let θ := π / (N:ℝ)
  have ht : Complex.exp ((θ:ℂ)*Complex.I) ∈ T N := by
    rw [mem_T hn,← Complex.exp_nat_mul]
    have eq : (N:ℂ)*((θ:ℂ)*Complex.I) = π*Complex.I := by
      dsimp [θ]
      push_cast
      have nz : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    rw [eq,Complex.exp_pi_mul_I]
  have h := g.top _ ht
  simpa [Complex.exp_re,θ,c] using h

/-- The next odd projection after c has a definite gap from c. -/
theorem Grid.next_gap (g : Grid N) {z : ℂ} (hz : z ∈ T N) :
    z.re = g.c ∨ 1-g.c^2 ≤ g.c-z.re := by
  by_cases h : z.re = g.c
  · exact .inl h
  right
  have a := T_unit g.pos hz
  have b := T_unit g.pos g.hv
  have hn₁ : z*g.v ≠ 1 := by
    intro e
    have eq : z = g.v⁻¹ := by rw [← one_div,eq_div_iff (unit_ne b)];exact e
    exact h (by rw [eq,unit_inv_re b];rfl)
  have hn₂ : z*g.v⁻¹ ≠ 1 := by
    rw [Ne,← div_eq_mul_inv, div_eq_one_iff_eq (unit_ne b)]
    exact fun he => h (congrArg Complex.re he)
  have sp := spacing_product a b (g.even_cap (T_mul_T g.pos hz g.hv) hn₁)
    (g.even_cap (T_mul_T g.pos hz (T_inv g.pos g.hv)) hn₂)
  change (1-(2*g.c^2-1)^2)*(1-g.c^2) ≤ (z.re-(2*g.c^2-1)*g.c)^2 at sp
  have hc := g.half_lt
  have hc1 := g.lt_one
  have lt : -g.c < -z.re := neg_lt_neg (lt_of_le_of_ne (g.top _ hz) h)
  have gap := gap_within hc hc1 (y := -g.c) (x := -z.re) le_rfl (by nlinarith) lt (by linarith)
  linarith [mul_nonneg (show 0 ≤ 1-g.c^2 by nlinarith) (show 0 ≤ g.c by linarith)]

theorem Grid.even_unique (g : Grid N) (hr : g.c < r) (hr1 : r < 1)
    (he : (-1:ℂ) ∈ H N) {z : ℂ} (hz : z ∈ T N) (eq : inner r (-1) = cross r z.re) :
    r = (g.c + Real.sqrt (g.c^2+3))/3 := by
  have hz' : -z ∈ T N := by rw [← mul_neg_one]; exact T_mul_H g.pos hz he
  have hc := g.half_lt
  have hc1 := g.lt_one
  unfold inner cross at eq
  rcases g.next_gap hz' with eg|eg
  · rw [Complex.neg_re] at eg
    have sq := Real.sq_sqrt (show 0 ≤ g.c^2+3 by positivity)
    have nn := Real.sqrt_nonneg (g.c^2+3)
    have e : (3*r-g.c)^2 = (Real.sqrt (g.c^2+3))^2 := by
      rw [show z.re = -g.c by linarith] at eq
      linarith
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with e|e <;> linarith
  · rw [Complex.neg_re] at eg
    have t := mul_pos (show 0 < 2*r-1 by linarith) (show 0 < g.c+z.re by nlinarith)
    have t' := mul_pos (sub_pos.2 hr) (show 0 < 3*r+g.c by linarith)
    linarith

theorem Grid.odd_unique (g : Grid N) (hr : g.c < r)
    (ho : (-1:ℂ) ∈ T N) {z : ℂ} (hz : z ∈ H N) (eq : outer z.re = cross r (-1)) :
    r = 2*Real.cos ((π/(N:ℝ))/2)-1 := by
  have hz' : -z ∈ T N := by rw [← neg_one_mul];exact T_mul_H g.pos ho hz
  have hc := g.half_lt
  have hc1 := g.lt_one
  unfold outer cross at eq
  rcases g.next_gap hz' with eg|eg
  · rw [Complex.neg_re] at eg
    have hN : (1:ℝ) ≤ N := by exact_mod_cast g.pos
    have lower : -π ≤ π/(N:ℝ) := by
      have hn := g.pos
      exact le_trans (by linarith [Real.pi_pos]) (by positivity : (0:ℝ) ≤ π/(N:ℝ))
    have upper : π/(N:ℝ) ≤ π := div_le_self Real.pi_pos.le hN
    rw [Real.cos_half lower upper,← g.c_eq]
    have sq := Real.sq_sqrt (show 0 ≤ (1+g.c)/2 by linarith)
    have nn := Real.sqrt_nonneg ((1+g.c)/2)
    have e : (1+r)^2 = (2*Real.sqrt ((1+g.c)/2))^2 := by linarith
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with e|e <;> linarith
  · rw [Complex.neg_re] at eg
    nlinarith

namespace Grid

theorem at_target (g : Grid N) (hr : g.c < r) (hr1 : r < 1)
    (hD : #(spectrum N r) ≤ target N) : r = radius N := by
  have hsum := g.spectral_count hr hr1
  have hn := g.size
  unfold target at hD
  obtain ⟨d,hd⟩ := card_pos.1 (show 0 < #((U N ∪ V N r) ∩ W N r) by omega)
  obtain ⟨hu,hw⟩ := mem_inter.1 hd
  rcases mem_union.1 hu with hu|hv
  · obtain ⟨ho,ed⟩ := g.only_outer hr hr1 hu hw
    have odd : ¬Even N := fun he => HT_excl g.pos ((mem_H g.pos).2 he.neg_one_pow) ho
    obtain ⟨x,hx,rfl⟩ := mem_image.1 hu
    obtain ⟨z,hz,rfl⟩ := mem_image.1 hx
    unfold radius
    simp only [ite_eq_right odd]
    exact g.odd_unique hr ho (mem_erase.1 hz).2 ed
  · obtain ⟨he,ed⟩ := g.only_inner hr hr1 hv hw
    have even : Even N := by
      rcases Nat.even_or_odd N with h|h
      · exact h
      · exact (HT_excl g.pos he ((mem_T g.pos).2 h.neg_one_pow)).elim
    obtain ⟨x,hx,rfl⟩ := mem_image.1 hw
    obtain ⟨z,hz,rfl⟩ := mem_image.1 hx
    have eq := g.even_unique hr hr1 he hz ed.symm
    rw [g.c_eq] at eq
    unfold radius
    simp only [ite_eq_left even]
    exact eq

theorem radius_spec (g : Grid N) :
    g.c < radius N ∧ radius N < 1 ∧ #(spectrum N (radius N)) = target N := by
  obtain ⟨r,hr,hr1,eq⟩ := g.sharp_radius
  rw [← g.at_target hr hr1 eq.le]
  exact ⟨hr,hr1,eq⟩

end Grid
end Fishburn.Sharp

#print axioms Fishburn.Sharp.Grid.radius_spec
