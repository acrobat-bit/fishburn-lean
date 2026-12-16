/-
The sharp upper construction for all n ≥ 7. Keep every vertex on the
outer circle and either all inner vertices or all except one.
-/
module

public import Fishburn.Chords

@[expose] public section

open Finset RareDistances
open scoped Classical

namespace Fishburn.Sharp

variable {N : ℕ} {r : ℝ}

/-- Strict support in direction p, written as division by the unit p. -/
theorem support_excludes {P : Finset ℂ} {x p : ℂ} {t : ℝ}
    (he : (x*p⁻¹).re = t)
    (hs : ∀ y ∈ P, y ≠ x → (y*p⁻¹).re < t) :
    x ∉ convexHull ℝ ((P : Set ℂ) \ {x}) := by
  let f := fun y : ℂ => (y*p⁻¹).re
  have hlin : IsLinearMap ℝ f := by
    constructor
    · intro a b
      simp only [f,add_mul, Complex.add_re]
    · intro a b
      simp only [f,Complex.real_smul,mul_assoc,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,Complex.mul_im,zero_mul,sub_zero,add_zero,smul_eq_mul]
      ring
  have sub : (P : Set ℂ) \ {x} ⊆ {z | f z < t} := fun y h => hs y h.1 h.2
  intro hx
  have bad : f x < t := convexHull_min sub (convex_halfSpace_lt hlin t) hx
  exact bad.ne he

theorem scaled_score (x p : ℂ) (r : ℝ) :
    ((r:ℂ)*x*p⁻¹).re = r*(x*p⁻¹).re := by
  simp only [mul_assoc, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem Grid.polygon_strict (g : Grid N) (hr : g.c < r) (hr1 : r < 1)
    {P : Finset ℂ} (hP : P ⊆ polygon N r) : StrictConvexPosition (P : Set ℂ) := by
  have h := g.pos
  have rpos : 0 < r := by linarith [g.half_lt]
  intro x hx
  rcases mem_union.1 (hP hx) with ho|hi
  · have one : (x*x⁻¹).re = 1 := by
      rw [mul_inv_cancel₀ (unit_ne (H_unit h ho)),Complex.one_re]
    refine support_excludes one ?_
    intro y hy hne
    rcases mem_union.1 (hP hy) with hyo|hyi
    · exact unit_re_lt (H_unit h (H_mul_H h hyo (H_inv h ho)))
        (ratio_not_one (H_unit h ho) hne)
    · obtain ⟨z,hz,rfl⟩ := mem_image.1 hyi
      rw [scaled_score]
      have lt : (z*x⁻¹).re ≤ g.c := g.top _ (T_mul_H h hz (H_inv h ho))
      nlinarith
  · obtain ⟨w,hw,rfl⟩ := mem_image.1 hi
    have score : ((r:ℂ)*w*w⁻¹).re = r := by
      rw [scaled_score,mul_inv_cancel₀ (unit_ne (T_unit h hw)),Complex.one_re,mul_one]
    refine support_excludes score ?_
    intro y hy hne
    rcases mem_union.1 (hP hy) with hyo|hyi
    · have hodd : y*w⁻¹ ∈ T N := by rw [mul_comm]; exact T_mul_H h (T_inv h hw) hyo
      exact (g.top _ hodd).trans_lt hr
    · obtain ⟨z,hz,rfl⟩ := mem_image.1 hyi
      have hzw : z ≠ w := fun e => hne (congrArg (fun b => (r:ℂ)*b) e)
      rw [scaled_score]
      have lt := unit_re_lt (H_unit h (T_mul_T h hz (T_inv h hw)))
        (ratio_not_one (T_unit h hw) hzw)
      exact mul_lt_of_lt_one_right rpos lt

theorem polygon_bad (hn : 4 ≤ N) (hr : 0 < r) (hr1 : r < 1)
    {P : Finset ℂ} (hi : H N ⊆ P) (hP : P ⊆ polygon N r) (hs : N < #P) :
    ¬ RegularSubset P := by
  rintro ⟨o,a,ha,m,hm,hreg⟩
  have h : 0 < N := by omega
  have hd : ∀ x ∈ P, dist x o = ‖a‖ := by
    intro x hx
    have hn' := Complex.norm_eq_one_of_pow_eq_one (hreg x hx) (by omega)
    rw [norm_div, div_eq_iff (norm_ne_zero_iff.2 ha), one_mul] at hn'
    rwa [dist_eq_norm]
  have h0 : ∀ x ∈ H N, dist x 0 = 1 := by
    intro x hx
    rw [dist_zero_right,H_unit h hx]
  have ho : o = 0 := by
    by_contra hne
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.1
      (show 2 < #(H N) by rw [card_H h];omega)
    rcases eq_or_eq_or_eq_of_dist_eq hne ((hd x (hi hx)).trans (hd y (hi hy)).symm)
      ((hd x (hi hx)).trans (hd z (hi hz)).symm) ((h0 x hx).trans (h0 y hy).symm)
      ((h0 x hx).trans (h0 z hz).symm) with hxy|hxz|hyz
    · exact xy hxy
    · exact xz hxz
    · exact yz hyz
  have hu : ∀ x ∈ P, ‖x‖ = 1 := by
    intro x hx
    have eq := (hd x hx).trans (hd 1 (hi (H_one h))).symm
    rwa [ho,dist_zero_right,dist_zero_right,norm_one] at eq
  have sub : P ⊆ H N := by
    intro x hx
    rcases mem_union.1 (hP hx) with ho'|hi'
    · exact ho'
    · obtain ⟨y,hy,rfl⟩ := mem_image.1 hi'
      exact (hr1.ne ((norm_scaled (T_unit h hy) hr).symm.trans (hu _ hx))).elim
  exact hs.not_ge ((card_le_card sub).trans (card_H h).le)

/-- This upper bound is exact, one distance better than the irrational
phase construction which suffices for the limit theorem. -/
theorem construction {n : ℕ} (hn : 7 ≤ n) :
    ∃ P : Finset ℂ, #P = n ∧ StrictConvexPosition (P : Set ℂ) ∧ ¬ RegularSubset P ∧
      #(distSet P) ≤ target ((n+1)/2) := by
  let N := (n+1)/2
  have h : 4 ≤ N := by dsimp [N]; omega
  obtain ⟨g⟩ := grid_exists h
  obtain ⟨r,hr,hr1,eq⟩ := g.sharp_radius
  have rpos : 0 < r := by linarith [g.half_lt]
  have sub : H N ⊆ polygon N r := fun _ hx => outer_in hx _
  obtain ⟨P,hi,hP,hc⟩ := exists_subsuperset_card_eq sub (n := n)
    (by rw [card_H g.pos];dsimp [N];omega)
    (by rw [card_polygon h rpos hr1]; dsimp [N];omega)
  exact ⟨P,hc,g.polygon_strict hr hr1 hP,
    polygon_bad h rpos hr1 hi hP (by rw [hc]; dsimp [N];omega),
    (spectral_upper g.pos hP).trans eq.le⟩

end Fishburn.Sharp

#print axioms Fishburn.Sharp.construction
