/-
Two pinned spectra of the same radius type force many common complex
quotients. Thus the ratio sets of the two layers are identical, small,
and closed under division. This avoids estimating full angular sumsets.
-/
module

public import Fishburn.Pins

@[expose] public section

open Finset RareDistances RareDistances.CircleAux
open scoped Classical

namespace Fishburn.Sharp

noncomputable def sites (P : Finset ℂ) (o : ℂ) (r : ℝ) :=
  (ring P o r).image (fun x => x-o)

variable {P : Finset ℂ} {o x y p q : ℂ} {r s t : ℝ}

theorem sites_card (P : Finset ℂ) (o : ℂ) (r : ℝ) :
    #(sites P o r) = #(ring P o r) :=
  card_image_of_injective _ (fun _ _ h => sub_left_injective h)

theorem mem_sites : x ∈ sites P o r ↔ x+o ∈ ring P o r := by
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.1 hx
    rwa [sub_add_cancel]
  · intro hx
    exact mem_image.2 ⟨x+o,hx,add_sub_cancel_right x o⟩

theorem sites_norm (hx : x ∈ sites P o r) : ‖x‖ = r := by
  have e := (mem_ring.1 (mem_sites.1 hx)).2
  rwa [dist_eq_norm,add_sub_cancel_right] at e

theorem sites_nz (h : 0 < r) (hx : x ∈ sites P o r) : x ≠ 0 :=
  norm_ne_zero_iff.1 ((sites_norm hx).trans_ne h.ne')

theorem sites_in (hx : x ∈ sites P o r) : x+o ∈ P := (mem_ring.1 (mem_sites.1 hx)).1

theorem sites_ne (h : r ∈ radii P o) : (sites P o r).Nonempty := by
  obtain ⟨z,hz,_,he⟩ := mem_radii.1 h
  exact ⟨z-o,mem_image.2 ⟨z,mem_ring.2 ⟨hz,he⟩,rfl⟩⟩

/-- Every distance to a fixed noncentral point has at most two preimages on
a circle. Here the circle carries the normalized quotients. -/
theorem quotient_fibers {Z : Finset ℂ} {R : ℝ} (hr : 0 < r)
    (hZ : ∀ z ∈ Z, ‖z‖ = R) :
    #Z ≤ 2 * #(Z.image (fun z => dist z 1 * r)) := by
  refine card_le_mul_card_image _ 2 fun d _ => ?_
  by_contra h
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.1 (not_le.1 h)
  have aux : ∀ w ∈ Z.filter (fun w => dist w 1 * r = d),
      dist w 0 = R ∧ dist w 1 * r = d := by
    intro w hw
    obtain ⟨hw1,hw2⟩ := mem_filter.1 hw
    exact ⟨by rw [dist_zero_right,hZ _ hw1],hw2⟩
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

theorem pin_image (hr : 0 < r) (hp : p ∈ sites P o r) (s : ℝ) :
    ((sites P o s).image (fun y => y/p)).image (fun z => dist z 1 * r)
      ⊆ insert 0 (lam P o (p+o) s) := by
  intro d hd
  obtain ⟨z,hz,rfl⟩ := mem_image.1 hd
  obtain ⟨y,hy,rfl⟩ := mem_image.1 hz
  rw [dist_eq_norm, div_sub_one (sites_nz hr hp), norm_div, sites_norm hp, div_mul_cancel₀ _ hr.ne']
  by_cases he : y = p
  · simp [he]
  refine mem_insert_of_mem (mem_lam.2 ⟨y+o,mem_sites.1 hy,
    fun h => he (add_right_cancel h),?_⟩)
  rw [dist_add_right, dist_comm, dist_eq_norm]

theorem pin_quotient_bound (hr : 0 < r) (hp : p ∈ sites P o r)
    (hq : q ∈ sites P o r) (s : ℝ) :
    #((sites P o s).image (fun y => y/p) ∪ (sites P o s).image (fun y => y/q)) ≤
      2 * (#(lam P o (p+o) s ∪ lam P o (q+o) s) + 1) := by
  let Z := (sites P o s).image (fun y => y/p) ∪ (sites P o s).image (fun y => y/q)
  have hn : ∀ z ∈ Z, ‖z‖ = s/r := by
    intro z hz
    rcases mem_union.1 hz with h|h
    · obtain ⟨y,hy,rfl⟩ := mem_image.1 h
      rw [norm_div,sites_norm hy,sites_norm hp]
    · obtain ⟨y,hy,rfl⟩ := mem_image.1 h
      rw [norm_div,sites_norm hy,sites_norm hq]
  have sub : Z.image (fun z => dist z 1 * r) ⊆
      insert 0 (lam P o (p+o) s ∪ lam P o (q+o) s) := by
    dsimp [Z]
    rw [image_union]
    intro d hd
    rcases mem_union.1 hd with h|h
    · rcases mem_insert.1 (pin_image hr hp s h) with e|e
      · exact mem_insert.2 (.inl e)
      · exact mem_insert_of_mem (mem_union_left _ e)
    · rcases mem_insert.1 (pin_image hr hq s h) with e|e
      · exact mem_insert.2 (.inl e)
      · exact mem_insert_of_mem (mem_union_right _ e)
  exact (quotient_fibers hr hn).trans
    (Nat.mul_le_mul_left 2 ((card_le_card sub).trans (card_insert_le _ _)))

theorem popular_transfer {X : Finset ℂ} (hp : p ≠ 0) (hq : q ≠ 0) :
    2 * #X ≤ #(X.image (fun x => x/p) ∪ X.image (fun x => x/q)) +
      #(X.filter (fun y => p/q*y ∈ X)) := by
  let U := X.image (fun x => x / p)
  let V := X.image (fun x => x / q)
  have cU : #U = #X := card_image_of_injective _ (fun _ _ h => (div_left_inj₀ hp).1 h)
  have cV : #V = #X := card_image_of_injective _ (fun _ _ h => (div_left_inj₀ hq).1 h)
  have ci : #(U ∩ V) ≤ #(X.filter fun y => p / q * y ∈ X) := by
    refine card_le_card_of_injOn (fun z => q * z) ?_ ?_
    · intro z hz
      obtain ⟨hu,hv⟩ := mem_inter.1 hz
      obtain ⟨a,ha,haz⟩ := mem_image.1 hu
      obtain ⟨b,hb,hbz⟩ := mem_image.1 hv
      have e1 : q * z = b := by rw [← hbz]; field_simp
      have e2 : p / q * (q * z) = a := by rw [← haz]; field_simp
      change q * z ∈ X.filter (fun y => p / q * y ∈ X)
      exact mem_filter.2 ⟨by rw [e1]; exact hb, by rw [e2]; exact ha⟩
    · intro _ _ _ _ hz
      exact mul_left_cancel₀ hq hz
  have := card_union_add_card_inter U V
  change 2 * #X ≤ #(U ∪ V) + _
  omega

namespace Balanced

theorem sites_size (b : Balanced P o) (hr : r ∈ radii P o) (hs : s ∈ radii P o)
    (rs : r ≠ s) :
    499 * #P ≤ 1000 * #(sites P o r) ∧ 1000 * #(sites P o r) ≤ 501 * #P := by
  rw [sites_card]
  have h : #(ring P o r ∪ ring P o s) ≤ #P :=
    card_le_card (union_subset (ring_subset _ _ _) (ring_subset _ _ _))
  rw [card_union_of_disjoint (disjoint_rings P o rs)] at h
  have := b.mass s hs
  exact ⟨b.mass r hr,by omega⟩

theorem transfers (b : Balanced P o) (hr : r ∈ radii P o)
    (hs : s ∈ radii P o) (rs : r ≠ s) {d : ℂ} (hd : d ∈ ratios (sites P o r))
    (ht : t = r ∨ t = s) :
    480 * #P ≤ 1000 * #((sites P o t).filter (fun y => d*y ∈ sites P o t)) := by
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_ratios.1 hd
  have hr0 := radii_pos hr
  have h := popular_transfer (X := sites P o t) (sites_nz hr0 hp) (sites_nz hr0 hq)
  have hbound := pin_quotient_bound hr0 hp hq t
  have hb := b.pin_budget hr hs rs (mem_sites.1 hp) (mem_sites.1 hq)
  have ht1 : 1000 * #(lam P o (p+o) t ∪ lam P o (q+o) t) ≤ 257 * #P := by
    rcases ht with h|h
    · exact h.symm ▸ hb.1
    · exact h.symm ▸ hb.2
  have ht' : t ∈ radii P o := by rcases ht with rfl|rfl <;> assumption
  have mass : 499 * #P ≤ 1000 * #(sites P o t) := by rw [sites_card];exact b.mass _ ht'
  have := b.size
  omega

theorem same_ratios (b : Balanced P o) (hr : r ∈ radii P o)
    (hs : s ∈ radii P o) (rs : r ≠ s) : ratios (sites P o r) ⊆ ratios (sites P o s) := by
  intro d hd
  have high := b.transfers hr hs rs hd (Or.inr (rfl : s = s))
  have := b.size
  obtain ⟨y,hy⟩ := card_pos.1
    (show 0 < #((sites P o s).filter (fun y => d*y ∈ sites P o s)) by omega)
  obtain ⟨hy1,hy2⟩ := mem_filter.1 hy
  exact mem_ratios.2 ⟨d*y,hy2,y,hy1,mul_div_cancel_right₀ d (sites_nz (radii_pos hs) hy1)⟩

end Balanced
end Fishburn.Sharp
