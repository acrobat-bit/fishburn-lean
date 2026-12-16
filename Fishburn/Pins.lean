/-
Uniform bounds on the union of two pinned distance sets of the same
type. In the two-circle case the other two types have used nearly all
the available slack, even if the two pins on the first circle differ.
-/
module

public import Fishburn.Balance

@[expose] public section

open Finset RareDistances RareDistances.CircleAux
open scoped Classical

namespace Fishburn.Sharp

theorem un_inter_bound (X Y Z : Finset ℝ) :
    #((X ∪ Y) ∩ Z) ≤ #(X ∩ Z) + #(Y ∩ Z) := by
  rw [union_inter_distrib_right]
  exact card_union_le _ _

theorem two_pin_cost {X Y J K D : Finset ℝ} {n : ℕ}
    (hd : 4 * #D ≤ 3*n) (hx : X ⊆ D) (hy : Y ⊆ D) (hj : J ⊆ D) (hk : K ⊆ D)
    (lj : 249*n ≤ 1000* #J) (lk : 249*n ≤ 1000* #K)
    (xj : 1000* #(X ∩ J) ≤ n) (xk : 1000* #(X ∩ K) ≤ n)
    (yj : 1000* #(Y ∩ J) ≤ n) (yk : 1000* #(Y ∩ K) ≤ n)
    (jk : 1000* #(J ∩ K) ≤ n) : 1000* #(X ∪ Y) ≤ 257*n := by
  have h1 := un_inter_bound X Y J
  have h2 := un_inter_bound X Y K
  have h3 := un_inter_bound (X∪Y) J K
  have h4 := card_union_add_card_inter (X∪Y) J
  have h5 := card_union_add_card_inter (X∪Y∪J) K
  have h6 := card_le_card (union_subset (union_subset (union_subset hx hy) hj) hk)
  omega

namespace Balanced

variable {P : Finset ℂ} {o p q : ℂ} {r s u v : ℝ}

theorem site_ne (hr : r ∈ radii P o) (hp : p ∈ ring P o r) : p ≠ o :=
  dist_pos.1 ((mem_ring.1 hp).2.symm ▸ radii_pos hr)

theorem large_lam (b : Balanced P o) (hp : p ≠ o) (hs : s ∈ radii P o) :
    249 * #P ≤ 1000 * #(lam P o p s) := by
  have := b.mass _ hs
  have := b.size
  have := card_erase_le_two_mul_card_lam P hp s
  have := pred_card_le_card_erase (s := ring P o s) (a := p)
  omega

theorem intersect (b : Balanced P o)
    (hr : r ∈ radii P o) (hs : s ∈ radii P o)
    (hu : u ∈ radii P o) (hv : v ∈ radii P o)
    (hp : p ∈ ring P o r) (hq : q ∈ ring P o u)
    (h : ¬(r = u ∧ s = v)) (h' : ¬(r = v ∧ s = u)) :
    1000 * #(lam P o p s ∩ lam P o q v) ≤ #P := by
  have high : ∀ w ∈ radii P o, (499/1000:ℝ) * #P ≤ #(ring P o w) := by
    intro w hw
    have a : (499:ℝ) * #P ≤ 1000 * #(ring P o w) := by exact_mod_cast b.mass w hw
    linarith
  have bound := b.few p q s v (site_ne hr hp) (site_ne hu hq) (radii_pos hs)
    (radii_pos hv) (high s hs) (high v hv)
    (by rwa [(mem_ring.1 hp).2,(mem_ring.1 hq).2])
    (by rwa [(mem_ring.1 hp).2,(mem_ring.1 hq).2])
  have claim : (1000:ℝ) * #(lam P o p s ∩ lam P o q v) ≤ #P := by linarith
  exact_mod_cast claim

theorem pin_budget (b : Balanced P o)
    (hr : r ∈ radii P o) (hs : s ∈ radii P o) (rs : r ≠ s)
    (hp : p ∈ ring P o r) (hq : q ∈ ring P o r) :
    1000 * #(lam P o p r ∪ lam P o q r) ≤ 257 * #P ∧
    1000 * #(lam P o p s ∪ lam P o q s) ≤ 257 * #P := by
  obtain ⟨z,hz,hzo,he⟩ := mem_radii.1 hs
  have hz' : z ∈ ring P o s := mem_ring.2 ⟨hz,he⟩
  have pm := (mem_ring.1 hp).1
  have qm := (mem_ring.1 hq).1
  have hpo := site_ne hr hp
  have self_cross : ∀ x ∈ ring P o r, ∀ y ∈ ring P o r,
      1000 * #(lam P o x r ∩ lam P o y s) ≤ #P := by
    intro x hx y hy
    exact b.intersect hr hr hr hs hx hy (fun e => rs e.2) (fun e => rs e.1)
  have self_other : ∀ x ∈ ring P o r, 1000 * #(lam P o x r ∩ lam P o z s) ≤ #P := by
    intro x hx
    exact b.intersect hr hr hs hs hx hz' (fun e => rs e.1) (fun e => rs e.1)
  have cross_other : ∀ x ∈ ring P o r, 1000 * #(lam P o x s ∩ lam P o z s) ≤ #P := by
    intro x hx
    exact b.intersect hr hs hs hs hx hz' (fun e => rs e.1) (fun e => rs e.1)
  constructor
  · exact two_pin_cost b.budget (lam_subset_distSet pm _) (lam_subset_distSet qm _)
      (lam_subset_distSet pm _) (lam_subset_distSet hz _)
      (b.large_lam hpo hs) (b.large_lam hzo hs)
      (self_cross p hp p hp) (self_other p hp) (self_cross q hq p hp) (self_other q hq)
      (cross_other p hp)
  · exact two_pin_cost b.budget (lam_subset_distSet pm _) (lam_subset_distSet qm _)
      (lam_subset_distSet pm _) (lam_subset_distSet hz _)
      (b.large_lam hpo hr) (b.large_lam hzo hs)
      (by rw [inter_comm];exact self_cross p hp p hp) (cross_other p hp)
      (by rw [inter_comm];exact self_cross p hp q hq) (cross_other q hq)
      (self_other p hp)

end Balanced
end Fishburn.Sharp
