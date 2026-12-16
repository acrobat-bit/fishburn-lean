/-
The union of the three squared-distance sets loses at most one element.
This section also constructs a radius giving exactly one coincidence.
-/
module

public import Fishburn.Grid

@[expose] public section

open Finset
open scoped Classical

namespace Fishburn.Sharp

noncomputable def A (N : ℕ) := ((H N).erase 1).image Complex.re
noncomputable def B (N : ℕ) := (T N).image Complex.re
noncomputable def U (N : ℕ) := (A N).image outer
noncomputable def V (N : ℕ) (r : ℝ) := (A N).image (inner r)
noncomputable def W (N : ℕ) (r : ℝ) := (B N).image (cross r)
noncomputable def spectrum (N : ℕ) (r : ℝ) := U N ∪ V N r ∪ W N r

variable {N : ℕ}

theorem count_projections {X : Finset ℂ} (hn : ∀ x ∈ X, ‖x‖ = 1)
    (hi : ∀ x ∈ X, x⁻¹ ∈ X) (h1 : 1 ∉ X) :
    2 * #(X.image Complex.re) = #X + if (-1:ℂ) ∈ X then 1 else 0 := by
  let R := X.image Complex.re
  let w := fun a : ℝ => #(X.filter (fun x => x.re = a))
  have count : ∀ a ∈ R, w a + (if a = -1 then 1 else 0) = 2 := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.1 ha
    have fiber : (X.filter (fun z => z.re = x.re)) = {x,x⁻¹} := by
      ext z
      rw [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hz,he⟩
        exact unit_re_eq (hn _ hz) (hn _ hx) he
      · rintro (rfl|rfl)
        · exact ⟨hx,rfl⟩
        · exact ⟨hi _ hx,unit_inv_re (hn _ hx)⟩
    have min : x.re = -1 ↔ x = -1 := by
      constructor
      · intro hre
        have eq : x.re = (-1:ℂ).re := by simpa only [Complex.neg_re,Complex.one_re] using hre
        rcases unit_re_eq (hn x hx) (by simp : ‖(-1:ℂ)‖ = 1) eq with e|e
        · exact e
        · simpa using e
      · rintro rfl
        simp
    dsimp [w]
    simp only [fiber,min]
    by_cases he : x = -1
    · simp [he]
    · have hxi : x ≠ x⁻¹ := by
        intro eq
        have hs : x^2 = (1:ℂ)^2 := by
          calc
            _ = x*x⁻¹ := by rw [sq, ← eq]
            _ = _ := by rw [mul_inv_cancel₀ (unit_ne (hn _ hx)),one_pow]
        rcases eq_or_eq_neg_of_sq_eq_sq x 1 hs with h|h
        · exact h1 (h ▸ hx)
        · exact he h
      rw [card_pair hxi,ite_eq_right he,add_zero]
  have neg : (-1:ℝ) ∈ R ↔ (-1:ℂ) ∈ X := by
    constructor
    · intro h
      obtain ⟨x,hx,hxr⟩ := mem_image.1 h
      have eq : x.re = (-1:ℂ).re := by simpa only [Complex.neg_re,Complex.one_re] using hxr
      rcases unit_re_eq (hn x hx) (by simp : ‖(-1:ℂ)‖ = 1) eq with e|e
      · exact e ▸ hx
      · have h' : x = -1 := by simpa using e
        exact h' ▸ hx
    · intro h
      exact mem_image.2 ⟨-1,h,by simp⟩
  have hsum := sum_congr (s₁ := R) rfl count
  have tot : (∑ a ∈ R, w a) = #X := (card_eq_sum_card_image Complex.re X).symm
  rw [sum_add_distrib,tot,sum_ite_eq',sum_const,smul_eq_mul,mul_comm] at hsum
  simp only [neg] at hsum
  exact hsum.symm

theorem count_terms (hn : 4 ≤ N) : #(A N) + #(A N) + #(B N) = (3*N)/2 := by
  have h : 0 < N := by omega
  have hA := count_projections (X := (H N).erase 1)
    (fun _ hx => H_unit h (mem_erase.1 hx).2)
    (fun _ hx => mem_erase.2 ⟨mt inv_eq_one.1 (mem_erase.1 hx).1,H_inv h (mem_erase.1 hx).2⟩)
    (notMem_erase _ _)
  have hB := count_projections (X := T N) (fun _ hx => T_unit h hx) (fun _ hx => T_inv h hx)
    (fun he => T_not_one h he rfl)
  have e : #((H N).erase 1) + 1 = N := (card_erase_add_one (H_one h)).trans (card_H h)
  have neg : (-1:ℂ) ∈ (H N).erase 1 ↔ (-1:ℂ) ∈ H N := by
    rw [mem_erase, and_iff_right (by norm_num : (-1:ℂ) ≠ 1)]
  simp only [neg] at hA
  rw [card_T hn] at hB
  unfold A B
  rcases neg_one_cases h with he|ho
  · rw [ite_eq_left he] at hA
    rw [ite_eq_right (HT_excl h he)] at hB
    omega
  · rw [ite_eq_right (fun he => HT_excl h he ho)] at hA
    rw [ite_eq_left ho] at hB
    omega

theorem count_sets (hn : 4 ≤ N) {r : ℝ} (hr : 0 < r) :
    #(U N) + #(V N r) + #(W N r) = (3*N)/2 := by
  have ou : Function.Injective outer := by
    intro x y e
    unfold outer at e
    linarith
  have inn : Function.Injective (inner r) := by
    intro x y e
    unfold inner at e
    exact sub_right_injective (mul_left_cancel₀ (show 2*r^2 ≠ 0 by positivity) e)
  have cr : Function.Injective (cross r) := by
    intro x y e
    unfold cross at e
    exact mul_left_cancel₀ (show 2*r ≠ 0 by positivity) (sub_right_injective e)
  unfold U V W
  rw [card_image_of_injective _ ou,card_image_of_injective _ inn,
    card_image_of_injective _ cr,count_terms hn]

namespace Grid

variable (g : Grid N) {r : ℝ}

theorem self_disjoint (hr : g.c < r) (hr1 : r < 1) : Disjoint (U N) (V N r) := by
  refine disjoint_left.2 ?_
  intro d hd hd'
  obtain ⟨x,hx,rfl⟩ := mem_image.1 hd
  obtain ⟨y,hy,he⟩ := mem_image.1 hd'
  obtain ⟨a,ha,rfl⟩ := mem_image.1 hx
  obtain ⟨b,hb,rfl⟩ := mem_image.1 hy
  obtain ⟨ha1,ha⟩ := mem_erase.1 ha
  obtain ⟨hb1,hb⟩ := mem_erase.1 hb
  exact no_outer_inner g.half_lt hr hr1 (unit_re_lt (H_unit g.pos hb) hb1)
    (g.self_gap ha hb hb1) he.symm

theorem only_outer (hr : g.c < r) (hr1 : r < 1) {d : ℝ}
    (ho : d ∈ U N) (hw : d ∈ W N r) :
    (-1:ℂ) ∈ T N ∧ d = cross r (-1) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.1 ho
  obtain ⟨y,hy,he⟩ := mem_image.1 hw
  obtain ⟨a,ha,rfl⟩ := mem_image.1 hx
  obtain ⟨b,hb,rfl⟩ := mem_image.1 hy
  have hn : b = -1 := by
    by_contra hn
    exact no_outer_cross g.half_lt hr hr1 (g.top _ hb)
      (g.mixed_gap (mem_erase.1 ha).2 hb hn) he.symm
  subst b
  exact ⟨hb, by simpa using he.symm⟩

theorem only_inner (hr : g.c < r) (hr1 : r < 1) {d : ℝ}
    (hi : d ∈ V N r) (hw : d ∈ W N r) :
    (-1:ℂ) ∈ H N ∧ d = inner r (-1) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.1 hi
  obtain ⟨y,hy,he⟩ := mem_image.1 hw
  obtain ⟨a,ha,rfl⟩ := mem_image.1 hx
  obtain ⟨b,hb,rfl⟩ := mem_image.1 hy
  obtain ⟨ha1,ha⟩ := mem_erase.1 ha
  have hn : a = -1 := by
    by_contra hn
    exact no_inner_cross g.half_lt hr hr1 (unit_re_lt (H_unit g.pos ha) ha1)
      (g.mixed_gap' hb ha ha1 hn) he.symm
  subst a
  exact ⟨ha,by simp⟩

/-- All coincidences across the three spectra have the same value, if any. -/
theorem collision (hr : g.c < r) (hr1 : r < 1) :
    #((U N ∪ V N r) ∩ W N r) ≤ 1 := by
  rcases neg_one_cases g.pos with he|ho
  · have sub : (U N ∪ V N r) ∩ W N r ⊆ {inner r (-1)} := by
      intro d hd
      obtain ⟨hu,hw⟩ := mem_inter.1 hd
      rcases mem_union.1 hu with hu|hv
      · exact (HT_excl g.pos he (g.only_outer hr hr1 hu hw).1).elim
      · exact mem_singleton.2 (g.only_inner hr hr1 hv hw).2
    exact (card_le_card sub).trans (card_singleton _).le
  · have sub : (U N ∪ V N r) ∩ W N r ⊆ {cross r (-1)} := by
      intro d hd
      obtain ⟨hu,hw⟩ := mem_inter.1 hd
      rcases mem_union.1 hu with hu|hv
      · exact mem_singleton.2 (g.only_outer hr hr1 hu hw).2
      · exact (HT_excl g.pos (g.only_inner hr hr1 hv hw).1 ho).elim
    exact (card_le_card sub).trans (card_singleton _).le

theorem spectral_count (hr : g.c < r) (hr1 : r < 1) :
    #(spectrum N r) + #((U N ∪ V N r) ∩ W N r) = (3*N)/2 := by
  have h := card_union_add_card_inter (U N ∪ V N r) (W N r)
  rw [card_union_of_disjoint (g.self_disjoint hr hr1)] at h
  exact h.trans (count_sets g.size (show 0 < r by linarith [g.half_lt]))

theorem spectral_lower (hr : g.c < r) (hr1 : r < 1) :
    target N ≤ #(spectrum N r) := by
  have := g.spectral_count hr hr1
  have := g.collision hr hr1
  unfold target
  omega

theorem sharp_radius (g : Grid N) :
    ∃ r : ℝ, g.c < r ∧ r < 1 ∧ #(spectrum N r) = target N := by
  suffices h : ∃ r : ℝ, g.c < r ∧ r < 1 ∧ ((U N ∪ V N r) ∩ W N r).Nonempty by
    obtain ⟨r,hr,hr1,hne⟩ := h
    refine ⟨r,hr,hr1,?_⟩
    have := g.spectral_count hr hr1
    have := g.collision hr hr1
    have := card_pos.2 hne
    unfold target
    omega
  rcases neg_one_cases g.pos with he|ho
  · obtain ⟨r,hr,hr1,e⟩ := even_radius g.half_lt g.lt_one
    refine ⟨r,hr,hr1,inner r (-1),mem_inter.2 ⟨mem_union_right _ ?_,?_⟩⟩
    · exact mem_image.2 ⟨-1,mem_image.2 ⟨-1,mem_erase.2 ⟨by norm_num, he⟩,by simp⟩,rfl⟩
    · have hv : -g.v ∈ T N := by
        rw [← mul_neg_one]
        exact T_mul_H g.pos g.hv he
      exact mem_image.2 ⟨-g.c,mem_image.2 ⟨-g.v,hv,Complex.neg_re _⟩,e.symm⟩
  · obtain ⟨r,hr,hr1,e⟩ := odd_radius g.half_lt g.lt_one
    have hv : -g.v ∈ H N := by rw [← neg_one_mul]; exact T_mul_T g.pos ho g.hv
    have hn : -g.v ≠ 1 := by
      intro eq
      have hh := congrArg Complex.re eq
      rw [Complex.neg_re, Complex.one_re] at hh
      change -g.c = 1 at hh
      linarith [g.half_lt]
    refine ⟨r,hr,hr1,outer (-g.c),mem_inter.2 ⟨mem_union_left _ ?_,?_⟩⟩
    · exact mem_image.2 ⟨-g.c,mem_image.2 ⟨-g.v,mem_erase.2 ⟨hn,hv⟩,Complex.neg_re _⟩,rfl⟩
    · exact mem_image.2 ⟨-1,mem_image.2 ⟨-1,ho,by simp⟩,e.symm⟩

end Grid
end Fishburn.Sharp
