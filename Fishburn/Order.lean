/-
The two layers lie on dense translates of the same finite rotation group.
The number of rotations is between ⌈n/2⌉ and 0.53 n.
-/
module

public import Fishburn.Transport
public import Fishburn.Grid

@[expose] public section

open Finset RareDistances RareDistances.CircleAux
open scoped Classical

namespace Fishburn.Sharp

theorem popular_sum {X : Finset ℂ} {n : ℕ} (hX : ∀ x ∈ X, x ≠ 0)
    (hp : ∀ d ∈ ratios X, 480 * n ≤ 1000 * #(X.filter (fun y => d*y ∈ X))) :
    #(ratios X) * (480*n) ≤ 1000 * (#X * #X) := by
  let q : ℂ × ℂ → ℂ := fun p => p.1 / p.2
  let w : ℂ → ℕ := fun d => #((X ×ˢ X).filter (fun p => q p = d))
  have low : ∀ d ∈ ratios X, 480*n ≤ 1000*w d := by
    intro d hd
    refine (hp d hd).trans (Nat.mul_le_mul_left _ ?_)
    refine card_le_card_of_injOn (fun y => (d*y,y)) ?_ ?_
    · intro y hy
      obtain ⟨hy1,hy2⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨mem_product.2 ⟨hy2,hy1⟩,mul_div_cancel_right₀ d (hX y hy1)⟩
    · intro x _ y _ he
      exact congrArg Prod.snd he
  have tot : (∑ d ∈ ratios X, w d) = #X * #X := by
    rw [← card_product]
    exact (card_eq_sum_card_image q (X ×ˢ X)).symm
  have hsum := sum_le_sum low
  rwa [sum_const,smul_eq_mul,← mul_sum,tot] at hsum

theorem popular_size {m a n : ℕ} (hn : 0 < n)
    (ha : 1000*a ≤ 501*n) (hm : m*(480*n) ≤ 1000*(a*a)) :
    1000*m ≤ 530*n := by
  have hsq := Nat.mul_le_mul ha ha
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 480*n by omega)
  calc 1000*m*(480*n) = 1000*(m*(480*n)) := by ring
    _ ≤ 1000*(1000*(a*a)) := Nat.mul_le_mul_left _ hm
    _ = 1000*a * (1000*a) := by ring
    _ ≤ 501*n * (501*n) := hsq
    _ = 251001*(n*n) := by ring
    _ ≤ 254400*(n*n) := Nat.mul_le_mul_right _ (by decide)
    _ = 530*n*(480*n) := by ring

namespace Balanced

variable {P : Finset ℂ} {o : ℂ} {r s : ℝ}

theorem rotation_bound (b : Balanced P o) (hr : r ∈ radii P o) (hs : s ∈ radii P o)
    (rs : r ≠ s) :
    1000 * #(ratios (sites P o r)) ≤ 530 * #P :=
  popular_size (by have := b.size;omega) (b.sites_size hr hs rs).2
    (popular_sum (fun _ hx => sites_nz (radii_pos hr) hx)
      (fun _ hd => b.transfers hr hs rs hd (.inl rfl)))

theorem exact_rotations (b : Balanced P o) (hr : r ∈ radii P o) (hs : s ∈ radii P o)
    (rs : r ≠ s) :
    ratios (sites P o r) = H #(ratios (sites P o r)) := by
  have small := b.rotation_bound hr hs rs
  have mass := (b.sites_size hr hs rs).1
  have big := b.size
  have nz : ∀ x ∈ sites P o r, x ≠ 0 := fun _ hx => sites_nz (radii_pos hr) hx
  obtain ⟨x,hx⟩ := sites_ne hr
  have low := ratio_card_ge hx (nz x hx)
  have pos : 0 < #(ratios (sites P o r)) := by omega
  refine eq_of_subset_of_card_le ?_ (card_H pos).le
  intro d hd
  exact (mem_H pos).2 (pow_ratio_card nz (by omega) hd)

theorem out_center (b : Balanced P o) (hr : r ∈ radii P o) (hs : s ∈ radii P o)
    (rs : r ≠ s) : o ∉ P := by
  have small := b.rotation_bound hr hs rs
  have mass := (b.sites_size hr hs rs).1
  have big := b.size
  exact no_center (B := sites P o r) b.convex (radii_pos hr)
    (fun _ hx => sites_in hx) (fun _ hx => sites_norm hx) (by omega)

theorem total (b : Balanced P o) (hr : r ∈ radii P o) (hs : s ∈ radii P o)
    (rs : r ≠ s) : #(sites P o r) + #(sites P o s) = #P := by
  have cov := b.two_cover hr hs rs
  rw [erase_eq_of_notMem (b.out_center hr hs rs)] at cov
  rw [sites_card,sites_card, ← card_union_of_disjoint (disjoint_rings P o rs),← cov]

/-- Retain the sizes, the upper bound on the grid order, and both exact
rotation sets as an interface to the normalized geometric argument. -/
theorem order_exists (b : Balanced P o) (hr : r ∈ radii P o) (hs : s ∈ radii P o)
    (rs : r ≠ s) :
    ∃ N : ℕ, 4 ≤ N ∧ (#P+1)/2 ≤ N ∧ 1000*N ≤ 530 * #P ∧
      ratios (sites P o r) = H N ∧ ratios (sites P o s) = H N := by
  let N := #(ratios (sites P o r))
  have H₁ : ratios (sites P o r) = H N := b.exact_rotations hr hs rs
  have eq := Subset.antisymm (b.same_ratios hr hs rs) (b.same_ratios hs hr rs.symm)
  have H₂ : ratios (sites P o s) = H N := eq.symm.trans H₁
  have tot := b.total hr hs rs
  obtain ⟨x,hx⟩ := sites_ne hr
  obtain ⟨y,hy⟩ := sites_ne hs
  have l₁ : #(sites P o r) ≤ N := ratio_card_ge hx (sites_nz (radii_pos hr) hx)
  have l₂ := ratio_card_ge hy (sites_nz (radii_pos hs) hy)
  rw [← eq] at l₂
  change #(sites P o s) ≤ N at l₂
  have hn := b.size
  exact ⟨N,by omega,by omega,b.rotation_bound hr hs rs,H₁,H₂⟩

end Balanced
end Fishburn.Sharp
