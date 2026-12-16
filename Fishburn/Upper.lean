/-
Two rotated regular M-gons on the same circle. Their relative phase has
infinite order. For odd n keep any n vertices including both marked points.
-/
module

public import Fishburn.Orbit
public import RareDistances.AnchorsAux1
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

open Finset RareDistances
open scoped Classical Real

namespace Fishburn

/-- A rotation through √2 full turns has infinite order. -/
theorem infinite_rotation :
    ∃ t : ℂ, ‖t‖ = 1 ∧ ∀ m : ℕ, 0 < m → t ^ m ≠ 1 := by
  let θ : ℝ := 2 * π * Real.sqrt 2
  refine ⟨Complex.exp (θ * Complex.I), Complex.norm_exp_ofReal_mul_I θ, ?_⟩
  intro m hm he
  rw [← Complex.exp_nat_mul] at he
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.1 he
  have eq : (↑((m:ℝ) * Real.sqrt 2) : ℂ) = ((k:ℝ) : ℂ) := by
    apply mul_right_cancel₀ (show (2 * (π:ℂ) * Complex.I) ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero)
    dsimp [θ] at hk
    push_cast at hk ⊢
    rw [← hk]
    ring
  have h := Complex.ofReal_inj.1 eq
  apply irrational_sqrt_two.ne_rational k (m:ℤ)
  push_cast
  rw [eq_div_iff (by positivity)]
  exact (mul_comm _ _).trans h

/-- On a circle the tangent at any point strictly separates all other points. -/
theorem strict_unit {A : Finset ℂ} (h : ∀ x ∈ A, ‖x‖ = 1) :
    StrictConvexPosition (A : Set ℂ) := by
  intro p hp hmem
  let f := fun z : ℂ => z.re * p.re + z.im * p.im
  have hlin : IsLinearMap ℝ f := by
    constructor
    · intro x y
      simp only [f, Complex.add_re, Complex.add_im]
      ring
    · intro a x
      simp only [f, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul]
      ring
  have h₁ : f p = 1 := by
    have e := AnchorsAux.norm_sq_eq p
    rw [h p hp, one_pow] at e
    dsimp [f]
    linarith
  have hs : (A : Set ℂ) \ {p} ⊆ {x | f x < 1} := by
    rintro x ⟨hx,hne⟩
    have hxp : x ≠ p := hne
    have d := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxp))
    rw [AnchorsAux.norm_sq_eq, Complex.sub_re, Complex.sub_im] at d
    have e := AnchorsAux.norm_sq_eq x
    rw [h x hx, one_pow] at e
    change f x < 1
    dsimp [f] at h₁ ⊢
    linarith
  have bad : f p < 1 := convexHull_min hs (convex_halfSpace_lt hlin 1) hmem
  exact bad.ne h₁

/-- Two distinct circles have at most two common points, so a regular polygon
containing at least three sites from the unit circle must have center 0. -/
theorem incompatible_phase {A : Finset ℂ} {t : ℂ}
    (size : 2 < #A) (h : ∀ x ∈ A, ‖x‖ = 1) (h₁ : 1 ∈ A) (ht : t ∈ A)
    (hinf : ∀ m : ℕ, 0 < m → t ^ m ≠ 1) : ¬ RegularSubset A := by
  rintro ⟨o,a,ha,m,hm,hreg⟩
  have hr : ∀ x ∈ A, dist x o = ‖a‖ := by
    intro x hx
    have hn := Complex.norm_eq_one_of_pow_eq_one (hreg x hx) (by omega)
    rw [norm_div, div_eq_iff (norm_ne_zero_iff.2 ha), one_mul] at hn
    rwa [dist_eq_norm]
  have h0 : ∀ x ∈ A, dist x 0 = 1 := by simpa only [dist_zero_right] using h
  have ho : o = 0 := by
    by_contra hne
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.1 size
    rcases eq_or_eq_or_eq_of_dist_eq hne ((hr x hx).trans (hr y hy).symm)
      ((hr x hx).trans (hr z hz).symm) ((h0 x hx).trans (h0 y hy).symm)
      ((h0 x hx).trans (h0 z hz).symm) with hxy|hxz|hyz
    · exact xy hxy
    · exact xz hxz
    · exact yz hyz
  have e₁ := hreg 1 h₁
  have e₂ := hreg t ht
  rw [ho, sub_zero, div_pow, one_pow, div_eq_iff (pow_ne_zero _ ha), one_mul] at e₁
  rw [ho, sub_zero, div_pow, ← e₁, div_one] at e₂
  exact hinf m (by omega) e₂

theorem dist_quotient (x : ℂ) {y : ℂ} (hy : ‖y‖ = 1) :
    dist (x / y) 1 = dist x y := by
  have hn : y ≠ 0 := norm_ne_zero_iff.1 (hy ▸ one_ne_zero)
  rw [dist_eq_norm, div_sub_one hn, norm_div, hy, div_one, dist_eq_norm]

end Fishburn

namespace Fishburn

/-- Each distance from 1 occurs on a pair of inverse roots, except possibly
the opposite point. Removing the root 1 gives the exact floor bound. -/
theorem self_bound {B : Finset ℂ} (h₁ : 1 ∈ B)
    (hn : ∀ x ∈ B, ‖x‖ = 1) (hi : ∀ x ∈ B, x⁻¹ ∈ B) :
    2 * #((B.erase 1).image (fun x => dist x 1)) ≤ #B := by
  let F : ℂ → ℝ := fun x => dist x 1
  let E := B.erase 1
  let S := E.image F
  let d := F (-1)
  let w := fun r => #(E.filter (fun x => F x = r))
  have lower : ∀ r ∈ S, 2 ≤ w r + if r = d then 1 else 0 := by
    intro r hr
    obtain ⟨x,hx,hxr⟩ := mem_image.1 hr
    have hxf : x ∈ E.filter (fun z => F z = r) := mem_filter.2 ⟨hx,hxr⟩
    split
    · have wpos : 0 < w r := card_pos.2 ⟨x,hxf⟩
      omega
    next hrd =>
      obtain ⟨hx1,hxB⟩ := mem_erase.1 hx
      have xne : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hn _ hxB]; exact one_ne_zero)
      have xi : x⁻¹ ∈ E := mem_erase.2 ⟨mt inv_eq_one.1 hx1, hi x hxB⟩
      have hxi : x ≠ x⁻¹ := by
        intro heq
        have e : x^2 = (1:ℂ)^2 := by
          calc
            _ = x * x⁻¹ := by rw [sq, ← heq]
            _ = _ := by rw [mul_inv_cancel₀ xne,one_pow]
        rcases eq_or_eq_neg_of_sq_eq_sq x 1 e with e' | e'
        · exact hx1 e'
        · exact hrd (hxr.symm.trans (congrArg F e'))
      have e : F x⁻¹ = r := by
        change dist x⁻¹ 1 = r
        rw [← one_div, dist_quotient 1 (hn _ hxB),dist_comm]
        exact hxr
      have w2 : 1 < w r := one_lt_card.2 ⟨x,hxf,x⁻¹,mem_filter.2 ⟨xi,e⟩,hxi⟩
      omega
  have hsum := sum_le_sum lower
  have tot : (∑ r ∈ S, w r) = #E := (card_eq_sum_card_image F E).symm
  rw [sum_add_distrib,tot,sum_const,smul_eq_mul] at hsum
  have small : (∑ r ∈ S, if r = d then 1 else 0) ≤ 1 := by
    simp only [sum_ite_eq']
    split_ifs <;> simp
  have card : #E+1 = #B := card_erase_add_one h₁
  change 2 * #S ≤ #B
  omega
end Fishburn

namespace Fishburn

/-- In a union of two rotated copies of B, there are only two kinds of
distances: a chord of B, or a distance from 1 to the other copy. -/
theorem pair_bound {A B : Finset ℂ} {t : ℂ} (h₁ : 1 ∈ B)
    (hn : ∀ x ∈ B, ‖x‖ = 1) (hq : ∀ x ∈ B, ∀ y ∈ B, x / y ∈ B) (ht : ‖t‖ = 1)
    (hA : A ⊆ B ∪ B.image (fun x => t * x)) :
    #(distSet A) ≤ #B + #B/2 := by
  let S := (B.erase 1).image (fun x => dist x 1)
  let U := B.image (fun x => dist (t*x) 1)
  have hi : ∀ x ∈ B, x⁻¹ ∈ B := by
    intro x hx
    rw [← one_div]
    exact hq 1 h₁ x hx
  have self : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → dist x y ∈ S := by
    intro x hx y hy hxy
    have yn : y ≠ 0 := norm_ne_zero_iff.1 (by rw [hn y hy]; exact one_ne_zero)
    exact mem_image.2 ⟨x/y, mem_erase.2
      ⟨fun e => hxy ((div_eq_one_iff_eq yn).1 e), hq _ hx _ hy⟩, dist_quotient x (hn y hy)⟩
  have cross : ∀ x ∈ B, ∀ y ∈ B, dist (t*x) y ∈ U := by
    intro x hx y hy
    refine mem_image.2 ⟨x/y,hq _ hx _ hy,?_⟩
    rw [← mul_div_assoc,dist_quotient _ (hn y hy)]
  have sub : distSet A ⊆ S ∪ U := by
    intro d hd
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_distSet.1 hd
    rcases mem_union.1 (hA hx) with hx'|hx'
    · rcases mem_union.1 (hA hy) with hy'|hy'
      · exact mem_union_left _ (self x hx' y hy' hne)
      · obtain ⟨z,hz,rfl⟩ := mem_image.1 hy'
        rw [dist_comm]
        exact mem_union_right _ (cross z hz x hx')
    · obtain ⟨w,hw,rfl⟩ := mem_image.1 hx'
      rcases mem_union.1 (hA hy) with hy'|hy'
      · exact mem_union_right _ (cross w hw y hy')
      · obtain ⟨z,hz,rfl⟩ := mem_image.1 hy'
        have wn : w ≠ z := fun e => hne (congrArg (fun b => t*b) e)
        have he : dist (t*w) (t*z) = dist w z := by
          rw [dist_eq_norm,← mul_sub,norm_mul,ht,one_mul,dist_eq_norm]
        rw [he]
        exact mem_union_left _ (self w hw z hz wn)
  have hc : 2 * #S ≤ #B := self_bound h₁ hn hi
  have hu : #U ≤ #B := card_image_le
  have hd := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- For every n ≥ 3 there is a strictly convex n-point example without
a regular embedding and with at most ⌊3⌈n/2⌉/2⌋ distances. -/
theorem example_bound {n : ℕ} (hn : 3 ≤ n) :
    ∃ A : Finset ℂ, #A = n ∧ StrictConvexPosition (A : Set ℂ) ∧ ¬ RegularSubset A ∧
      #(distSet A) ≤ (n+1)/2 + ((n+1)/2)/2 := by
  let M := (n+1)/2
  have hM : 0 < M := by dsimp [M]; omega
  let B := Polynomial.nthRootsFinset M (1:ℂ)
  have hcard : #B = M := (Complex.isPrimitiveRoot_exp _ hM.ne').card_nthRootsFinset
  have hB : ∀ x, x ∈ B ↔ x ^ M = 1 := fun _ => Polynomial.mem_nthRootsFinset hM _
  have h₁ : 1 ∈ B := Polynomial.one_mem_nthRootsFinset hM
  have hnorm : ∀ x ∈ B, ‖x‖ = 1 := fun x hx =>
    Complex.norm_eq_one_of_pow_eq_one ((hB x).1 hx) hM.ne'
  have hq : ∀ x ∈ B, ∀ y ∈ B, x / y ∈ B := by
    intro x hx y hy
    rw [hB, div_pow, (hB x).1 hx, (hB y).1 hy, div_one]
  obtain ⟨t,ht,hinf⟩ := infinite_rotation
  have ht0 : t ≠ 0 := norm_ne_zero_iff.1 (by rw [ht]; exact one_ne_zero)
  let T := B ∪ B.image (fun x => t*x)
  have dis : Disjoint B (B.image (fun x => t*x)) := by
    refine disjoint_left.2 ?_
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.1 hz'
    have e := (hB _).1 hz
    rw [mul_pow,(hB _).1 hx,mul_one] at e
    exact hinf M hM e
  have card : #T = M+M := by
    dsimp [T]
    rw [card_union_of_disjoint dis, card_image_of_injective _ (mul_right_injective₀ ht0), hcard]
  have inc : ({1,t} : Finset ℂ) ⊆ T := by
    intro x hx
    rcases mem_insert.1 hx with rfl|h'
    · exact mem_union_left _ h₁
    · rw [mem_singleton] at h'
      subst x
      exact mem_union_right _ (mem_image.2 ⟨1,h₁,mul_one t⟩)
  have tne : 1 ≠ t := by simpa using (hinf 1 (by decide)).symm
  obtain ⟨A,ij,sub,ca⟩ := exists_subsuperset_card_eq inc (n := n)
    (by rw [card_pair tne]; omega) (by dsimp [M] at card; omega)
  have ha : ∀ x ∈ A, ‖x‖ = 1 := by
    intro x hx
    rcases mem_union.1 (sub hx) with hx'|hx'
    · exact hnorm x hx'
    · obtain ⟨y,hy,rfl⟩ := mem_image.1 hx'
      rw [norm_mul,ht,hnorm y hy,one_mul]
  have bad := incompatible_phase (show 2 < #A by omega) ha
    (ij (by simp : (1:ℂ) ∈ ({1,t} : Finset ℂ))) (ij (by simp : t ∈ ({1,t} : Finset ℂ))) hinf
  have bound := pair_bound h₁ hnorm hq ht sub
  rw [hcard] at bound
  exact ⟨A,ca,strict_unit ha,bad,bound⟩

end Fishburn

#print axioms Fishburn.example_bound
