/-
The one-circle part of the Fishburn argument. Use the finite set of complex
ratios directly, so a subgroup classification theorem is unnecessary.
-/
module

public import RareDistances.Chains
public import RareDistances.Counting
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset RareDistances
open scoped Classical

namespace Fishburn

/-- All points are vertices of one regular polygon, given by the roots of unity
after a translation and multiplication by a nonzero complex number. -/
def RegularSubset (A : Finset ℂ) : Prop :=
  ∃ o a : ℂ, a ≠ 0 ∧ ∃ m : ℕ, 3 ≤ m ∧ ∀ p ∈ A, ((p - o) / a) ^ m = 1

/-- All radial quotients. We use this only when zero is absent from B. -/
noncomputable def ratios (B : Finset ℂ) : Finset ℂ :=
  (B ×ˢ B).image (fun xy => xy.1 / xy.2)

theorem mem_ratios {B : Finset ℂ} {d : ℂ} :
    d ∈ ratios B ↔ ∃ x ∈ B, ∃ y ∈ B, x / y = d := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩, hxy, h⟩ := mem_image.1 h
    exact ⟨x, (mem_product.1 hxy).1, y, (mem_product.1 hxy).2, h⟩
  · rintro ⟨x,hx,y,hy,h⟩
    exact mem_image.2 ⟨(x,y),mem_product.2 ⟨hx,hy⟩,h⟩

theorem ratio_ne_zero {B : Finset ℂ} (hB : ∀ x ∈ B, x ≠ 0)
    {d : ℂ} (hd : d ∈ ratios B) : d ≠ 0 := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_ratios.1 hd
  exact div_ne_zero (hB x hx) (hB y hy)

theorem ratio_card_ge {B : Finset ℂ} {p : ℂ} (hp : p ∈ B) (hp0 : p ≠ 0) :
    #B ≤ #(ratios B) := by
  refine card_le_card_of_injOn (fun x => x / p) ?_ ?_
  · intro x hx
    exact mem_ratios.2 ⟨x,hx,p,hp,rfl⟩
  · intro x _ y _ hxy
    exact (div_left_inj₀ hp0).1 hxy

/-- A ratio of a set with fewer than 3|B|/2 ratios has more than |B|/2
representations. The possible denominators are the elements being counted. -/
theorem popular {B : Finset ℂ} (hB : ∀ x ∈ B, x ≠ 0)
    (hs : 2 * #(ratios B) < 3 * #B) {d : ℂ} (hd : d ∈ ratios B) :
    #B < 2 * #(B.filter fun y => d * y ∈ B) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_ratios.1 hd
  have ha0 := hB a ha
  have hb0 := hB b hb
  let U := B.image (fun x => x / a)
  let V := B.image (fun y => y / b)
  have cU : #U = #B := card_image_of_injective _ (fun _ _ h => (div_left_inj₀ ha0).1 h)
  have cV : #V = #B := card_image_of_injective _ (fun _ _ h => (div_left_inj₀ hb0).1 h)
  have cu : #(U ∪ V) ≤ #(ratios B) := by
    apply card_le_card
    refine union_subset ?_ ?_
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.1 hz
      exact mem_ratios.2 ⟨x,hx,a,ha,rfl⟩
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.1 hz
      exact mem_ratios.2 ⟨y,hy,b,hb,rfl⟩
  have ci : #(U ∩ V) ≤ #(B.filter fun y => a / b * y ∈ B) := by
    refine card_le_card_of_injOn (fun z => b * z) ?_ ?_
    · intro z hz
      obtain ⟨hu,hv⟩ := mem_inter.1 hz
      obtain ⟨x,hx,hxz⟩ := mem_image.1 hu
      obtain ⟨y,hy,hyz⟩ := mem_image.1 hv
      have e1 : b * z = y := by rw [← hyz]; field_simp
      have e2 : a / b * (b * z) = x := by rw [← hxz]; field_simp
      change b * z ∈ B.filter (fun y => a / b * y ∈ B)
      exact mem_filter.2 ⟨by rw [e1]; exact hy, by rw [e2]; exact hx⟩
    · intro _ _ _ _ hz
      exact mul_left_cancel₀ hb0 hz
  have := card_union_add_card_inter U V
  omega

theorem ratio_div {B : Finset ℂ} (hB : ∀ x ∈ B, x ≠ 0)
    (hs : 2 * #(ratios B) < 3 * #B) {d e : ℂ}
    (hd : d ∈ ratios B) (he : e ∈ ratios B) : d / e ∈ ratios B := by
  let X := B.filter fun y => d * y ∈ B
  let Y := B.filter fun y => e * y ∈ B
  have h1 : #B < 2 * #X := popular hB hs hd
  have h2 : #B < 2 * #Y := popular hB hs he
  have hu : #(X ∪ Y) ≤ #B := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have := card_union_add_card_inter X Y
  obtain ⟨y,hy⟩ := card_pos.1 (show 0 < #(X ∩ Y) by omega)
  obtain ⟨hX,hY⟩ := mem_inter.1 hy
  have hy0 := hB y (mem_filter.1 hX).1
  exact mem_ratios.2 ⟨_,(mem_filter.1 hX).2,_,(mem_filter.1 hY).2, mul_div_mul_right _ _ hy0⟩

/-- Multiplying the finite ratio set by any one of its elements permutes it.
Taking the product of all its elements gives a common exponent. -/
theorem pow_ratio_card {B : Finset ℂ} (hB : ∀ x ∈ B, x ≠ 0)
    (hs : 2 * #(ratios B) < 3 * #B) {d : ℂ} (hd : d ∈ ratios B) :
    d ^ #(ratios B) = 1 := by
  have h0 := ratio_ne_zero hB hd
  have h1 : (1 : ℂ) ∈ ratios B := by
    simpa only [div_self h0] using ratio_div hB hs hd hd
  have inj : Function.Injective (fun x : ℂ => d * x) := fun _ _ h => mul_left_cancel₀ h0 h
  have same : (ratios B).image (fun x => d * x) = ratios B := by
    apply eq_of_subset_of_card_le _ (card_image_of_injective _ inj).ge
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.1 hz
    simpa only [one_div, div_inv_eq_mul] using ratio_div hB hs hd (ratio_div hB hs h1 hx)
  have prod0 : (∏ x ∈ ratios B, x) ≠ 0 := prod_ne_zero_iff.2 fun _ h => ratio_ne_zero hB h
  have prod1 : (∏ x ∈ ratios B, d * x) = ∏ x ∈ ratios B, x := by
    calc
      _ = ∏ x ∈ (ratios B).image (fun x => d * x), x := (prod_image inj.injOn).symm
      _ = _ := by rw [same]
  rw [prod_mul_distrib, prod_const] at prod1
  exact mul_right_cancel₀ prod0 (prod1.trans (one_mul _).symm)

theorem overlap_card {B : Finset ℂ} (hB : ∀ x ∈ B, x ≠ 0)
    (hs : #(ratios B) + 2 ≤ 2 * #B) {p : ℂ} (hp : p ∈ B) :
    ∃ d : ℂ, d ≠ 1 ∧ d * p ∈ B ∧ d⁻¹ * p ∈ B := by
  let X := B.image (fun x => x / p)
  let Y := B.image (fun y => p / y)
  have hp0 := hB p hp
  have cx : #X = #B := card_image_of_injective _ (fun _ _ h => (div_left_inj₀ hp0).1 h)
  have cy : #Y = #B := by
    refine card_image_iff.2 ?_
    intro a ha b hb heq
    have h1 := hB a ha
    have h2 := hB b hb
    have heq' : p / a = p / b := heq
    rw [div_eq_div_iff h1 h2] at heq'
    exact (mul_left_cancel₀ hp0 heq').symm
  have hu : #(X ∪ Y) ≤ #(ratios B) := by
    apply card_le_card
    refine union_subset ?_ ?_
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.1 hz
      exact mem_ratios.2 ⟨x,hx,p,hp,rfl⟩
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.1 hz
      exact mem_ratios.2 ⟨p,hp,y,hy,rfl⟩
  have := card_union_add_card_inter X Y
  have hlarge : 1 < #(X ∩ Y) := by omega
  have hb := pred_card_le_card_erase (s := X ∩ Y) (a := 1)
  obtain ⟨d,hd⟩ := card_pos.1 (show 0 < #((X ∩ Y).erase 1) by omega)
  obtain ⟨hd1,hdXY⟩ := mem_erase.1 hd
  obtain ⟨hdX,hdY⟩ := mem_inter.1 hdXY
  obtain ⟨x,hx,hx'⟩ := mem_image.1 hdX
  obtain ⟨y,hy,hy'⟩ := mem_image.1 hdY
  refine ⟨d,hd1,?_,?_⟩
  · rw [← hx', div_mul_cancel₀ _ hp0]
    exact hx
  · rw [← hy', inv_div, div_mul_cancel₀ _ hp0]
    exact hy

theorem ratio_count {A B : Finset ℂ} {o : ℂ} {r : ℝ}
    (hr : 0 < r) (hb : ∀ x ∈ B, x + o ∈ A) (hn : ∀ x ∈ B, ‖x‖ = r) :
    #(ratios B) ≤ 2 * #(distSet A) + 1 := by
  have nz : ∀ x ∈ B, x ≠ 0 := fun x hx =>
    norm_ne_zero_iff.1 ((hn x hx).trans_ne hr.ne')
  have unit : ∀ d ∈ ratios B, dist d 0 = 1 := by
    intro d hd
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_ratios.1 hd
    rw [dist_zero_right, norm_div, hn x hx, hn y hy, div_self hr.ne']
  let f : ℂ → ℝ := fun d => dist d 1 * r
  let H := (ratios B).erase 1
  have hIm : H.image f ⊆ distSet A := by
    intro δ hδ
    obtain ⟨d,hd,rfl⟩ := mem_image.1 hδ
    obtain ⟨hd1,hd'⟩ := mem_erase.1 hd
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_ratios.1 hd'
    have hy0 := nz y hy
    refine mem_distSet.2 ⟨x+o,hb x hx,y+o,hb y hy,?_,?_⟩
    · intro he
      have exy : x = y := add_right_cancel he
      exact hd1 (by rw [exy, div_self hy0])
    · have eq : x / y - 1 = (x-y)/y := by field_simp
      dsimp [f]
      rw [dist_add_right, dist_eq_norm, dist_eq_norm, eq, norm_div, hn y hy,
        div_mul_cancel₀ _ hr.ne']
  have hcard : #H ≤ 2 * #(H.image f) := by
    refine card_le_mul_card_image _ 2 fun δ _ => ?_
    by_contra h
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.1 (not_le.1 h)
    have aux : ∀ w ∈ H.filter (fun w => f w = δ), dist w 0 = 1 ∧ dist w 1 * r = δ := by
      intro w hw
      obtain ⟨hw1,hw2⟩ := mem_filter.1 hw
      exact ⟨unit w (mem_erase.1 hw1).2,hw2⟩
    obtain ⟨x0,x1⟩ := aux x hx
    obtain ⟨y0,y1⟩ := aux y hy
    obtain ⟨z0,z1⟩ := aux z hz
    rcases eq_or_eq_or_eq_of_dist_eq (show (0:ℂ) ≠ 1 from zero_ne_one)
      (x0.trans y0.symm) (x0.trans z0.symm)
      (mul_right_cancel₀ hr.ne' (x1.trans y1.symm))
      (mul_right_cancel₀ hr.ne' (x1.trans z1.symm)) with h|h|h
    · exact hxy h
    · exact hxz h
    · exact hyz h
  have hsub := card_le_card hIm
  have he : #(ratios B) - 1 ≤ #H := pred_card_le_card_erase
  omega

/-- A large near-subgroup on a circle cannot be strictly separated from
its center. At the point where a separating functional is closest to zero,
two symmetric partners would contradict extremality in that direction. -/
theorem support_nonneg {B : Finset ℂ} {r : ℝ} (hr : 0 < r)
    (hn : ∀ x ∈ B, ‖x‖ = r) (hs : #(ratios B) + 2 ≤ 2 * #B)
    (f : ℂ →L[ℝ] ℝ) : ∃ x ∈ B, 0 ≤ f x := by
  by_contra! hneg
  have nz : ∀ x ∈ B, x ≠ 0 := fun x hx =>
    norm_ne_zero_iff.1 ((hn x hx).trans_ne hr.ne')
  obtain ⟨p,hp,hmax⟩ := exists_max_image B (fun z => f z) (card_pos.1 (by omega))
  obtain ⟨d,hd1,hd,hi⟩ := overlap_card nz hs hp
  have hnorm : ‖d‖ = 1 := by
    have he := hn (d*p) hd
    rw [norm_mul, hn p hp] at he
    exact mul_right_cancel₀ hr.ne' (he.trans (one_mul _).symm)
  have hreal : d.re < 1 := by
    have he := congrArg (fun t : ℝ => t ^ 2) hnorm
    simp only [Complex.sq_norm, Complex.normSq_apply, one_pow] at he
    by_contra! h
    have hre : d.re = 1 := by nlinarith [sq_nonneg d.im]
    have him : d.im = 0 := by nlinarith
    exact hd1 (Complex.ext hre him)
  have hsum : d * p + d⁻¹ * p = (2 * d.re) • p := by
    rw [← add_mul, Complex.inv_eq_conj hnorm, Complex.real_smul]
    congr 1
    apply Complex.ext <;> simp
    ring
  have ef := congrArg f hsum
  rw [map_add, map_smul, smul_eq_mul] at ef
  have h₁ : f (d*p) ≤ f p := hmax _ hd
  have h₂ : f (d⁻¹*p) ≤ f p := hmax _ hi
  nlinarith [mul_pos (sub_pos.2 hreal) (neg_pos.2 (hneg p hp))]

theorem no_center {A B : Finset ℂ} {o : ℂ} {r : ℝ}
    (hc : StrictConvexPosition (A : Set ℂ)) (hr : 0 < r)
    (hb : ∀ x ∈ B, x + o ∈ A) (hn : ∀ x ∈ B, ‖x‖ = r)
    (hs : #(ratios B) + 2 ≤ 2 * #B) : o ∉ A := by
  intro ho
  have nz : ∀ x ∈ B, x ≠ 0 := fun x hx =>
    norm_ne_zero_iff.1 ((hn x hx).trans_ne hr.ne')
  let S := (↑(A.erase o) : Set ℂ)
  have hoS : o ∉ convexHull ℝ S := by
    have hS : S = (A : Set ℂ) \ {o} := by ext; simp [S, and_comm]
    rw [hS]
    exact hc o ho
  have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ _
  have hclosed : IsClosed (convexHull ℝ S) :=
    ((A.erase o).finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_closed_point hconv hclosed hoS
  have hneg : ∀ x ∈ B, f x < 0 := by
    intro x hx
    have hxo : x + o ≠ o := by
      intro h
      exact nz x hx (add_right_cancel (h.trans (zero_add o).symm))
    have hmem : x + o ∈ S := mem_erase.2 ⟨hxo,hb x hx⟩
    have hlt := (hf (x+o) (subset_convexHull ℝ _ hmem)).trans hu
    rw [map_add] at hlt
    linarith
  obtain ⟨x,hx,hfx⟩ := support_nonneg hr hn hs f
  exact (hneg x hx).not_ge hfx

/-- Once the configuration lies on one circle apart from the potential
center, the threshold condition implies a regular embedding. -/
theorem one_circle {A : Finset ℂ} (hc : StrictConvexPosition (A : Set ℂ))
    (hsize : 8 ≤ #A) (hD : 4 * #(distSet A) + 2 < 3 * #A) {o : ℂ} {r : ℝ}
    (hr : 0 < r) (hall : ∀ p ∈ A, p ≠ o → dist p o = r) :
    RegularSubset A := by
  let B := (A.erase o).image (fun p => p - o)
  have cB : #B = #(A.erase o) := card_image_of_injective _ (fun _ _ h => sub_left_injective h)
  have ha := pred_card_le_card_erase (s := A) (a := o)
  have large : 3 ≤ #B := by omega
  have hb : ∀ x ∈ B, x + o ∈ A := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.1 hx
    rw [sub_add_cancel]
    exact (mem_erase.1 hp).2
  have hn : ∀ x ∈ B, ‖x‖ = r := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.1 hx
    rw [← dist_eq_norm]
    exact hall p (mem_erase.1 hp).2 (mem_erase.1 hp).1
  have hB : ∀ x ∈ B, x ≠ 0 := fun x hx =>
    norm_ne_zero_iff.1 ((hn x hx).trans_ne hr.ne')
  have bound := ratio_count hr hb hn
  have ho := no_center hc hr hb hn (by omega)
  have full : #B = #A := by rw [cB,erase_eq_of_notMem ho]
  have hs : 2 * #(ratios B) < 3 * #B := by omega
  obtain ⟨a,ha⟩ := card_pos.1 (show 0 < #B by omega)
  refine ⟨o,a,hB a ha,#(ratios B),large.trans (ratio_card_ge ha (hB a ha)),?_⟩
  intro p hp
  have hpo : p ≠ o := by rintro rfl; exact ho hp
  exact pow_ratio_card hB hs (mem_ratios.2
    ⟨p-o,mem_image_of_mem (fun x => x-o) (mem_erase.2 ⟨hpo,hp⟩),a,ha,rfl⟩)

theorem of_concentric {A : Finset ℂ} {k : ℕ} (hc : StrictConvexPosition (A : Set ℂ))
    (hsize : 4*k+8 ≤ #A) (hD : 2 * #(distSet A) ≤ #A + 2*k) {o : ℂ} {r : ℝ}
    (hr : 0 < r) (hall : ∀ p ∈ A, p ≠ o → dist p o = r) :
    RegularSubset A :=
  one_circle hc (by omega) (by omega) hr hall

end Fishburn
