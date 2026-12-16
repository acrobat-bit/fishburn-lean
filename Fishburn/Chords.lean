/-
From the algebraic spectrum to Euclidean lengths. Points are expressed
relative to a center o, a nonzero complex scale a and the inner scale r.
-/
module

public import Fishburn.Spectrum

@[expose] public section

open Finset RareDistances
open scoped Classical ComplexConjugate

namespace Fishburn.Sharp

variable {N : ℕ} {r : ℝ}

theorem dot_id {x y : ℂ} (hy : ‖y‖ = 1) :
    (x*y⁻¹).re = x.re*y.re+x.im*y.im := by
  rw [Complex.inv_eq_conj hy,Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem chord_sq {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (s t : ℝ) :
    dist ((s:ℂ)*x) ((t:ℂ)*y)^2 = s^2 + t^2 - 2*s*t*(x*y⁻¹).re := by
  rw [dot_id hy, dist_eq_norm, AnchorsAux.norm_sq_eq]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero]
  linarith [congrArg (fun u => s^2*u) (unit_coordinates hx),
    congrArg (fun u => t^2*u) (unit_coordinates hy)]

theorem outer_sq {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    dist x y ^ 2 = outer (x*y⁻¹).re := by
  have e := chord_sq hx hy 1 1
  rw [Complex.ofReal_one,one_mul,one_mul] at e
  unfold outer
  linarith

theorem inner_sq {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (r : ℝ) :
    dist ((r:ℂ)*x) ((r:ℂ)*y)^2 = inner r (x*y⁻¹).re := by
  rw [chord_sq hx hy]
  unfold inner
  ring

theorem cross_sq {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (r : ℝ) :
    dist ((r:ℂ)*x) y ^ 2 = cross r (x*y⁻¹).re := by
  have e := chord_sq hx hy r 1
  rw [Complex.ofReal_one,one_mul] at e
  unfold cross
  linarith

theorem ratio_not_one {x y : ℂ} (hy : ‖y‖ = 1) (hne : x ≠ y) : x*y⁻¹ ≠ 1 := by
  rw [Ne, ← div_eq_mul_inv, div_eq_one_iff_eq (unit_ne hy)]
  exact hne

theorem mem_U {z : ℂ} (hz : z ∈ H N) (hne : z ≠ 1) : outer z.re ∈ U N :=
  mem_image.2 ⟨z.re,mem_image.2 ⟨z,mem_erase.2 ⟨hne,hz⟩,rfl⟩,rfl⟩

theorem mem_V {z : ℂ} (hz : z ∈ H N) (hne : z ≠ 1) (r : ℝ) : inner r z.re ∈ V N r :=
  mem_image.2 ⟨z.re,mem_image.2 ⟨z,mem_erase.2 ⟨hne,hz⟩,rfl⟩,rfl⟩

theorem mem_W {z : ℂ} (hz : z ∈ T N) (r : ℝ) : cross r z.re ∈ W N r :=
  mem_image.2 ⟨z.re,mem_image.2 ⟨z,hz,rfl⟩,rfl⟩

noncomputable def polygon (N : ℕ) (r : ℝ) := H N ∪ (T N).image (fun z => (r:ℂ)*z)

theorem outer_in {x : ℂ} (hx : x ∈ H N) (r : ℝ) : x ∈ polygon N r :=
  mem_union_left _ hx

theorem inner_in {x : ℂ} (hx : x ∈ T N) (r : ℝ) : (r:ℂ)*x ∈ polygon N r :=
  mem_union_right _ (mem_image.2 ⟨x,hx,rfl⟩)

theorem norm_scaled {x : ℂ} (hx : ‖x‖ = 1) (hr : 0 < r) : ‖(r:ℂ)*x‖ = r := by
  rw [norm_mul,hx,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]

theorem different_norm {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hr : 0 < r) (hr1 : r < 1) : (r:ℂ)*x ≠ y := by
  intro e
  have := norm_scaled hx hr
  rw [e,hy] at this
  exact hr1.ne this.symm

theorem card_polygon (hn : 4 ≤ N) (hr : 0 < r) (hr1 : r < 1) : #(polygon N r) = N+N := by
  have h : 0 < N := by omega
  have dis : Disjoint (H N) ((T N).image (fun z => (r:ℂ)*z)) := by
    refine disjoint_left.2 ?_
    intro y hy hy'
    obtain ⟨x,hx,rfl⟩ := mem_image.1 hy'
    exact different_norm (T_unit h hx) (H_unit h hy) hr hr1 rfl
  have nz : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold polygon
  rw [card_union_of_disjoint dis,card_image_of_injective _ (mul_right_injective₀ nz),
    card_H h,card_T hn]

theorem spectral_upper {P : Finset ℂ} (h : 0 < N) (hP : P ⊆ polygon N r) :
    #(distSet P) ≤ #(spectrum N r) := by
  refine card_le_card_of_injOn (fun d : ℝ => d^2) ?_ ?_
  · intro d hd
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_distSet.1 hd
    change dist x y ^ 2 ∈ U N ∪ V N r ∪ W N r
    rcases mem_union.1 (hP hx) with hx'|hx'
    · rcases mem_union.1 (hP hy) with hy'|hy'
      · rw [outer_sq (H_unit h hx') (H_unit h hy')]
        exact mem_union_left _ (mem_union_left _ (mem_U (H_mul_H h hx' (H_inv h hy'))
          (ratio_not_one (H_unit h hy') hne)))
      · obtain ⟨z,hz,rfl⟩ := mem_image.1 hy'
        rw [dist_comm,cross_sq (T_unit h hz) (H_unit h hx')]
        exact mem_union_right _ (mem_W (T_mul_H h hz (H_inv h hx')) _)
    · obtain ⟨w,hw,rfl⟩ := mem_image.1 hx'
      rcases mem_union.1 (hP hy) with hy'|hy'
      · rw [cross_sq (T_unit h hw) (H_unit h hy')]
        exact mem_union_right _ (mem_W (T_mul_H h hw (H_inv h hy')) _)
      · obtain ⟨z,hz,rfl⟩ := mem_image.1 hy'
        have wn : w ≠ z := fun e => hne (congrArg (fun b => (r:ℂ)*b) e)
        rw [inner_sq (T_unit h hw) (T_unit h hz)]
        exact mem_union_left _ (mem_union_right _ (mem_V (T_mul_T h hw (T_inv h hz))
          (ratio_not_one (T_unit h hz) wn) r))
  · intro d hd e he eq
    rcases eq_or_eq_neg_of_sq_eq_sq d e eq with h|h
    · exact h
    · linarith [pos_of_mem_distSet hd,pos_of_mem_distSet he]

end Fishburn.Sharp
