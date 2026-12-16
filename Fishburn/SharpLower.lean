/-
Every angular step in the two interlaced grids is realized even after
the small number of omitted sites. This gives the sharp integer bound.
-/
module

public import Fishburn.Interlace

@[expose] public section

open Finset RareDistances RareDistances.CircleAux
open scoped Classical

namespace Fishburn.Sharp

theorem realizes {X Y Z : Finset ℂ} (sub : X ⊆ Z)
    (count : #Z < #Y + #X) (yn : ∀ y ∈ Y, ‖y‖ = 1) {d : ℂ} (hne : d ≠ 0)
    (map : ∀ y ∈ Y, d*y ∈ Z) :
    ∃ x ∈ X, ∃ y ∈ Y, x*y⁻¹ = d := by
  have := hits sub hne map
  obtain ⟨y,hy⟩ := card_pos.1 (show 0 < #(Y.filter (fun y => d*y ∈ X)) by omega)
  obtain ⟨hy1,hy2⟩ := mem_filter.1 hy
  exact ⟨_,hy2,_,hy1,by rw [mul_assoc,mul_inv_cancel₀ (unit_ne (yn _ hy1)),mul_one]⟩

namespace Layers

variable {P : Finset ℂ} (l : Layers P) {x y : ℂ}

noncomputable def normalized := (distSet P).image (fun d => (d/l.R)^2)

theorem realize_pair (hx : l.a*x ∈ sites P l.o l.R ∨ l.a*x ∈ sites P l.o l.S)
    (hy : l.a*y ∈ sites P l.o l.R ∨ l.a*y ∈ sites P l.o l.S) (ne : x ≠ y) :
    dist x y ^ 2 ∈ l.normalized := by
  have hp : l.a*x+l.o ∈ P := hx.elim sites_in sites_in
  have hq : l.a*y+l.o ∈ P := hy.elim sites_in sites_in
  have hne : l.a*x+l.o ≠ l.a*y+l.o :=
    fun e => ne (mul_left_cancel₀ l.anz (add_right_cancel e))
  exact mem_image.2 ⟨_,mem_distSet.2 ⟨_,hp,_,hq,hne,rfl⟩,
    by rw [scaled_pair,l.norm_a,mul_div_cancel_left₀ _ l.r_out.ne']⟩

theorem scaled_site (hy : y ∈ l.Y) :
    l.a*((l.r:ℂ)*y) ∈ sites P l.o l.S := by
  rw [← mul_assoc]
  exact l.Ymem.1 hy

theorem outer_all (l : Layers P) : U l.N ⊆ l.normalized := by
  intro d hd
  obtain ⟨z,hz,rfl⟩ := mem_image.1 hd
  obtain ⟨w,hw,rfl⟩ := mem_image.1 hz
  obtain ⟨hne,hw⟩ := mem_erase.1 hw
  have size : #(H l.N) < #l.X + #l.X := by
    rw [card_H l.pos]
    have := l.upper
    have := l.denseX
    have := l.bal.size
    omega
  obtain ⟨x,hx,y,hy,e⟩ := realizes l.Xsub size
    (fun _ hz => H_unit l.pos (l.Xsub hz)) (unit_ne (H_unit l.pos hw))
    (fun _ hz => H_mul_H l.pos hw (l.Xsub hz))
  have ne : x ≠ y := by
    rintro rfl
    exact hne (e.symm.trans (mul_inv_cancel₀ (unit_ne (H_unit l.pos (l.Xsub hx)))))
  rw [← e,← outer_sq (H_unit l.pos (l.Xsub hx)) (H_unit l.pos (l.Xsub hy))]
  exact l.realize_pair (.inl (l.Xmem.1 hx)) (.inl (l.Xmem.1 hy)) ne

theorem inner_all (l : Layers P) : V l.N l.r ⊆ l.normalized := by
  intro d hd
  obtain ⟨z,hz,rfl⟩ := mem_image.1 hd
  obtain ⟨w,hw,rfl⟩ := mem_image.1 hz
  obtain ⟨hne,hw⟩ := mem_erase.1 hw
  have size : #(T l.N) < #l.Y + #l.Y := by
    rw [card_T l.size]
    have := l.upper
    have := l.denseY
    have := l.bal.size
    omega
  obtain ⟨x,hx,y,hy,e⟩ := realizes l.Ysub size (fun _ hz => l.Yunit hz)
    (unit_ne (H_unit l.pos hw)) (fun v hv => by
      rw [mul_comm];exact T_mul_H l.pos (l.Ysub hv) hw)
  have ne : x ≠ y := by
    rintro rfl
    exact hne (e.symm.trans (mul_inv_cancel₀ (unit_ne (l.Yunit hx))))
  rw [← e,← inner_sq (l.Yunit hx) (l.Yunit hy)]
  exact l.realize_pair (.inr (l.scaled_site hx)) (.inr (l.scaled_site hy))
    (fun h => ne (mul_left_cancel₀ l.rn h))

theorem cross_all (l : Layers P) : W l.N l.r ⊆ l.normalized := by
  intro d hd
  obtain ⟨z,hz,rfl⟩ := mem_image.1 hd
  obtain ⟨w,hw,rfl⟩ := mem_image.1 hz
  have size : #(T l.N) < #l.X + #l.Y := by
    rw [card_T l.size,l.total]
    have := l.upper
    have := l.bal.size
    omega
  obtain ⟨x,hx,y,hy,e⟩ := realizes l.Ysub size
    (fun _ hz => H_unit l.pos (l.Xsub hz)) (unit_ne (T_unit l.pos hw))
    (fun _ hz => T_mul_H l.pos hw (l.Xsub hz))
  have yn := H_unit l.pos (l.Xsub hy)
  rw [← e,← cross_sq (l.Yunit hx) yn]
  exact l.realize_pair (.inr (l.scaled_site hx)) (.inl (l.Xmem.1 hy))
    (different_norm (l.Yunit hx) yn l.rp l.r1)

theorem realized (l : Layers P) : #(spectrum l.N l.r) ≤ #(distSet P) :=
  (card_le_card (union_subset (union_subset l.outer_all l.inner_all) l.cross_all)).trans
    card_image_le

theorem grid_lower (l : Layers P) : target l.N ≤ #(distSet P) := by
  obtain ⟨g⟩ := grid_exists l.size
  exact (g.spectral_lower (l.inside g) l.r1).trans l.realized

theorem sharp_lower (l : Layers P) : target ((#P+1)/2) ≤ #(distSet P) := by
  have := l.grid_lower
  have := l.lower
  unfold target at *
  omega

end Layers

theorem one_layer {P : Finset ℂ} {o : ℂ} (b : Balanced P o) (h : #(radii P o) ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ P, p ≠ o → dist p o = r := by
  have := b.size
  have card := pred_card_le_card_erase (s := P) (a := o)
  obtain ⟨q,hq⟩ := card_pos.1 (show 0 < #(P.erase o) by omega)
  obtain ⟨hqo,hq⟩ := mem_erase.1 hq
  have h₁ : dist q o ∈ radii P o := mem_radii.2 ⟨q,hq,hqo,rfl⟩
  refine ⟨dist q o,dist_pos.2 hqo,?_⟩
  intro p hp hpo
  exact card_le_one.1 h _ (mem_radii.2 ⟨p,hp,hpo,rfl⟩) _ h₁

/-- For all sufficiently large n, fewer than the claimed number of
distances forces a regular embedding. -/
theorem below_target :
    ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ #P → StrictConvexPosition (P : Set ℂ) →
      #(distSet P) < target ((#P+1)/2) → RegularSubset P := by
  obtain ⟨m,hm⟩ := balance
  refine ⟨m,?_⟩
  intro P hn hc hD
  have dh := hD
  unfold target at dh
  obtain ⟨o,b⟩ := hm P hn hc (by omega)
  have big := b.size
  by_cases h : 1 < #(radii P o)
  · obtain ⟨l⟩ := layers_of_two b h
    exact (hD.not_ge l.sharp_lower).elim
  · obtain ⟨r,hr,hall⟩ := one_layer b (not_lt.1 h)
    exact one_circle hc (by omega) (by omega) hr hall

end Fishburn.Sharp

#print axioms Fishburn.Sharp.below_target
