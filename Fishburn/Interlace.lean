/-
A dense pair of layers has to be staggered. A support functional excludes
both equal directions and an inner vertex at or behind the midpoint of a
pair of neighboring outer sites.
-/
module

public import Fishburn.Layers

@[expose] public section

open Finset RareDistances RareDistances.CircleAux
open scoped Classical

namespace Fishburn.Sharp

theorem hits {X Y Z : Finset ℂ} (sub : X ⊆ Z) {d : ℂ} (hne : d ≠ 0)
    (map : ∀ y ∈ Y, d*y ∈ Z) :
    #Y + #X ≤ #Z + #(Y.filter (fun y => d*y ∈ X)) := by
  have h : #(Y.filter (fun y => ¬ d*y ∈ X)) ≤ #(Z \ X) := by
    refine card_le_card_of_injOn (fun y => d*y) ?_ (mul_right_injective₀ hne).injOn
    intro y hy
    obtain ⟨hy1,hy2⟩ := mem_filter.1 hy
    exact mem_sdiff.2 ⟨map y hy1,hy2⟩
  rw [card_sdiff_of_subset sub] at h
  have := card_le_card sub
  have := card_filter_add_card_filter_not (s := Y) (fun y => d*y ∈ X)
  omega

theorem hits_twice {X Y Z : Finset ℂ} (sub : X ⊆ Z)
    (count : 2 * #Z < #Y + 2 * #X) {d : ℂ} (hne : d ≠ 0)
    (map : ∀ y ∈ Y, d*y ∈ Z) (map' : ∀ y ∈ Y, d⁻¹*y ∈ Z) :
    ∃ y ∈ Y, d*y ∈ X ∧ d⁻¹*y ∈ X := by
  let I := Y.filter (fun y => d*y ∈ X)
  let J := Y.filter (fun y => d⁻¹*y ∈ X)
  have a : #Y + #X ≤ #Z + #I := hits sub hne map
  have b : #Y + #X ≤ #Z + #J := hits sub (inv_ne_zero hne) map'
  have u : #(I ∪ J) ≤ #Y := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have := card_union_add_card_inter I J
  obtain ⟨y,hy⟩ := card_pos.1 (show 0 < #(I ∩ J) by omega)
  obtain ⟨h1,h2⟩ := mem_inter.1 hy
  exact ⟨y,(mem_filter.1 h1).1,(mem_filter.1 h1).2,(mem_filter.1 h2).2⟩

theorem extreme_functional {P : Finset ℂ} {x o : ℂ}
    (hc : StrictConvexPosition (P : Set ℂ)) (hx : x+o ∈ P) :
    ∃ f : ℂ →L[ℝ] ℝ, ∀ z : ℂ, z+o ∈ P → z ≠ x → f z < f x := by
  let S := (↑(P.erase (x+o)) : Set ℂ)
  have hcut : x+o ∉ convexHull ℝ S := by
    have hS : S = (P : Set ℂ) \ {x+o} := by ext; simp [S, and_comm]
    rw [hS]
    exact hc _ hx
  have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ _
  have hclosed : IsClosed (convexHull ℝ S) :=
    ((P.erase (x+o)).finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_closed_point hconv hclosed hcut
  refine ⟨f,?_⟩
  intro z hz hn
  have mem : z+o ∈ S := mem_erase.2 ⟨fun e => hn (add_right_cancel e),hz⟩
  have lt := (hf _ (subset_convexHull ℝ _ mem)).trans hu
  rw [map_add,map_add] at lt
  exact lt_of_add_lt_add_right lt

namespace Layers

variable {P : Finset ℂ} (l : Layers P)

/-- A selected inner site has larger support value than any outer site.
The maximum on the outer layer is nonnegative in every direction. -/
theorem above_outer {y : ℂ} (hy : y ∈ l.Y) :
    ∃ f : ℂ →L[ℝ] ℝ, 0 < f (l.b*y) ∧ ∀ x ∈ l.X, f (l.a*x) < f (l.b*y) := by
  have hy' := l.Ymem.1 hy
  obtain ⟨f,hf⟩ := extreme_functional l.bal.convex (sites_in hy')
  have below : ∀ z ∈ sites P l.o l.R, f z < f (l.b*y) := by
    intro z hz
    refine hf z (sites_in hz) ?_
    intro eq
    exact l.lt.ne ((sites_norm hy').symm.trans ((congrArg norm eq.symm).trans (sites_norm hz)))
  have small : #(ratios (sites P l.o l.R)) + 2 ≤ 2 * #(sites P l.o l.R) := by
    rw [l.out_rot,card_H l.pos,← l.Xcard]
    have := l.upper
    have := l.bal.size
    have := l.denseX
    omega
  obtain ⟨x,hx,ht⟩ := support_nonneg l.r_out (fun _ hz => sites_norm hz) small f
  exact ⟨f,ht.trans_lt (below x hx),fun _ hz => below _ (l.Xmem.1 hz)⟩

theorem radius_gt {d : ℂ} (hd : ‖d‖ = 1)
    (map : ∀ y ∈ l.Y, d*y ∈ H l.N) (map' : ∀ y ∈ l.Y, d⁻¹*y ∈ H l.N) :
    d.re < l.r := by
  have cnt : 2 * #(H l.N) < #l.Y + 2 * #l.X := by
    rw [card_H l.pos]
    have := l.upper
    have := l.denseX
    have := l.denseY
    have := l.bal.size
    omega
  obtain ⟨y,hy,h1,h2⟩ := hits_twice l.Xsub cnt (unit_ne hd) map map'
  obtain ⟨f,hpos,hf⟩ := l.above_outer hy
  have e : l.b*y = l.r • (l.a*y) := by rw [b,Complex.real_smul]; ring
  have sum : l.a*(d*y)+l.a*(d⁻¹*y) = (2*d.re) • (l.a*y) := by
    have aux : d + d⁻¹ = ((2*d.re:ℝ):ℂ) := by
      rw [Complex.inv_eq_conj hd]
      apply Complex.ext <;> simp
      ring
    rw [← mul_add,← add_mul,aux,Complex.real_smul]
    ring
  have ht := congrArg f sum
  rw [map_add,map_smul,smul_eq_mul] at ht
  have s := add_lt_add (hf _ h1) (hf _ h2)
  rw [ht,e,map_smul,smul_eq_mul] at s
  rw [e,map_smul,smul_eq_mul] at hpos
  have fp : 0 < f (l.a*y) := pos_of_mul_pos_right hpos l.rp.le
  exact lt_of_mul_lt_mul_right (by linarith : d.re * f (l.a*y) < l.r * f (l.a*y)) fp.le

theorem Ysub (l : Layers P) : l.Y ⊆ T l.N := by
  rcases l.alternative with h|h
  · have bad := l.radius_gt (d := 1) (by simp) (fun _ hy => by simpa using h hy)
      (fun _ hy => by simpa using h hy)
    rw [Complex.one_re] at bad
    exact (l.r1.not_gt bad).elim
  · exact h

theorem inside (g : Grid l.N) : g.c < l.r :=
  l.radius_gt (T_unit l.pos g.hv)
    (fun _ hy => T_mul_T l.pos g.hv (l.Ysub hy))
    (fun _ hy => T_mul_T l.pos (T_inv l.pos g.hv) (l.Ysub hy))

/-- All sites of the original polygon occur among the two regular layers. -/
theorem cover (l : Layers P) :
    P ⊆ (polygon l.N l.r).image (fun z => l.a*z + l.o) := by
  have hcov := l.bal.two_cover l.out l.inn l.lt.ne'
  rw [erase_eq_of_notMem (l.bal.out_center l.out l.inn l.lt.ne')] at hcov
  intro z hz
  rw [hcov] at hz
  rcases mem_union.1 hz with hx|hy
  · have x : (z-l.o)/l.a ∈ l.X := mem_image.2
      ⟨z-l.o,mem_image.2 ⟨z,hx,rfl⟩,rfl⟩
    exact mem_image.2 ⟨_,outer_in (l.Xsub x) _,
      by rw [mul_div_cancel₀ _ l.anz,sub_add_cancel]⟩
  · have y : (z-l.o)/l.b ∈ l.Y := mem_image.2
      ⟨z-l.o,mem_image.2 ⟨z,hy,rfl⟩,rfl⟩
    refine mem_image.2 ⟨_,inner_in (l.Ysub y) _,?_⟩
    rw [← mul_assoc]
    change l.b*((z-l.o)/l.b) + l.o = z
    rw [mul_div_cancel₀ _ l.bnz,sub_add_cancel]

end Layers
end Fishburn.Sharp
