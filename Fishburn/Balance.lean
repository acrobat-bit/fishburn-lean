/-
The endpoint 4D ≤ 3n.  A star from a pin p and all the self spectra force
every occupied positive layer to have at least 499n/1000 sites.
-/
module

public import Fishburn.Lower

@[expose] public section

open Finset RareDistances RareDistances.CircleAux
open scoped Classical

namespace Fishburn.Sharp

structure Balanced (P : Finset ℂ) (o : ℂ) : Prop where
  size : 100000 ≤ #P
  convex : StrictConvexPosition (P : Set ℂ)
  budget : 4 * #(distSet P) ≤ 3 * #P
  few : FewCommon P o (499/1000) (1/1000)
  mass : ∀ r ∈ radii P o, 499 * #P ≤ 1000 * #(ring P o r)

theorem mass_numeric {ε δ M t n d x : ℝ}
    (hM : 0 ≤ M) (ht : 0 ≤ t) (htM : t ≤ M)
    (he : 0 ≤ ε) (he' : ε * (M+1) ≤ 1/100000)
    (hd : 0 ≤ δ) (hd' : δ * (M+1)^2 ≤ 1/100000)
    (hn : 100000 * (M+1) ≤ n) (hD : 4*d ≤ 3*n)
    (hcost : n - x/2 ≤ d + 1 + t*(1+ε*n) + (2*t)^2*(δ*n)) :
    499*n ≤ 1000*x := by
  have hn0 : 0 ≤ n := by linarith
  have a : t*ε ≤ 1/100000 := by linarith [mul_le_mul_of_nonneg_right htM he]
  have b : (2*t)^2*δ ≤ 4/100000 := by
    have v := pow_le_pow_left₀ ht (show t ≤ M+1 by linarith) 2
    linarith [mul_le_mul_of_nonneg_right v hd]
  linarith [mul_le_mul_of_nonneg_right a hn0,mul_le_mul_of_nonneg_right b hn0]

theorem balance :
    ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ #P → StrictConvexPosition (P : Set ℂ) →
      4 * #(distSet P) ≤ 3 * #P → ∃ o : ℂ, Balanced P o := by
  obtain ⟨c,hc,large⟩ := large_circle
  let M := ⌈2/c⌉₊
  have hm : 2 ≤ ((M:ℝ)+1)*c := by
    have h1 : 2/c ≤ M := Nat.le_ceil _
    rw [div_le_iff₀ hc] at h1
    linarith
  let ε := min c (1 / (100000*((M:ℝ)+1)))
  let δ := 1 / (100000*((M:ℝ)+1)^2)
  have hε : 0 < ε := by unfold ε; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hεc : ε ≤ c := min_le_left _ _
  have hεu : ε * ((M:ℝ)+1) ≤ 1/100000 := by
    have h₁ : ε ≤ 1 / (100000*((M:ℝ)+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith
  have hδu : δ * ((M:ℝ)+1)^2 ≤ 1/100000 := by
    have h₁ : δ ≤ 1 / (100000*((M:ℝ)+1)^2) := le_rfl
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith
  have hδm : ((M:ℝ)+1)^2 * δ ≤ 1/8 := by linarith
  obtain ⟨N,hN⟩ := common_uniform hε hδ
  obtain ⟨L,hL⟩ := common_uniform (ε := 499/1000) (δ := 1/1000) (by norm_num) (by norm_num)
  refine ⟨max (max N L) (100000*(M+1)),?_⟩
  intro P hn hconv hD
  have h₀ : N ≤ #P := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have h₁ : L ≤ #P := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have h₂ : 100000*(M+1) ≤ #P := (le_max_right _ _).trans hn
  obtain ⟨o,r,hring⟩ := large P (by omega) hconv (by omega)
  change c * #P ≤ (#(ring P o r):ℝ) at hring
  have heavy : 1 < #(ring P o r) := by
    have v : (M:ℝ)+1 ≤ #P := by exact_mod_cast (show M+1 ≤ #P by omega)
    have w := mul_le_mul_of_nonneg_right v hc.le
    have hh : (1:ℝ) < #(ring P o r) := by linarith
    exact_mod_cast hh
  have hr : 0 < r := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.1 heavy
    have h₃ := (mem_ring.1 hx).2
    have h₄ := (mem_ring.1 hy).2
    by_contra! hle
    have x0 : dist x o = 0 := le_antisymm (by linarith) dist_nonneg
    have y0 : dist y o = 0 := le_antisymm (by linarith) dist_nonneg
    exact ne ((dist_eq_zero.1 x0).trans (dist_eq_zero.1 y0).symm)
  have few : FewCommon P o ε δ := hN P h₀ (by omega) o
  have hk : 2 * #(distSet P) ≤ #P + 2*(#P/4+1) := by omega
  have count : #(radii P o) ≤ M :=
    card_radii_le_of_distinct hk few hr hring hεc hm hδ.le hδm (by omega)
  refine ⟨o,by omega,hconv,hD,hL P h₁ (by omega) o,?_⟩
  intro s hs
  obtain ⟨p,hp,hpo,rfl⟩ := mem_radii.1 hs
  have cost := two_families few hε.le hδ.le hp hpo
  have bound : (4:ℝ) * #(distSet P) ≤ 3 * #P := by exact_mod_cast hD
  have size : 100000 * ((M:ℝ)+1) ≤ #P := by exact_mod_cast h₂
  exact_mod_cast mass_numeric (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_le.2 count)
    hε.le hεu hδ.le hδu size bound cost

namespace Balanced

variable {P : Finset ℂ} {o : ℂ} (b : Balanced P o)

theorem disjoint_rings (P : Finset ℂ) (o : ℂ) {r s : ℝ} (h : r ≠ s) :
    Disjoint (ring P o r) (ring P o s) := by
  refine disjoint_left.2 ?_
  intro x hx hy
  exact h ((mem_ring.1 hx).2.symm.trans (mem_ring.1 hy).2)

theorem at_most_two (b : Balanced P o) : #(radii P o) ≤ 2 := by
  by_contra! h
  obtain ⟨r,hr,s,hs,t,ht,rs,rt,st⟩ := two_lt_card.1 h
  have un : #(ring P o r ∪ ring P o s ∪ ring P o t) ≤ #P :=
    card_le_card (union_subset (union_subset (ring_subset _ _ _) (ring_subset _ _ _))
      (ring_subset _ _ _))
  rw [card_union_of_disjoint (disjoint_union_left.2
    ⟨disjoint_rings P o rt,disjoint_rings P o st⟩),
    card_union_of_disjoint (disjoint_rings P o rs)] at un
  have := b.size
  have := b.mass _ hr
  have := b.mass _ hs
  have := b.mass _ ht
  omega

theorem two_cover (b : Balanced P o) {r s : ℝ} (hr : r ∈ radii P o)
    (hs : s ∈ radii P o) (rs : r ≠ s) :
    P.erase o = ring P o r ∪ ring P o s := by
  have eq : ({r,s} : Finset ℝ) = radii P o := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rw [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact hr
      · exact hs
    · rw [card_pair rs]; exact b.at_most_two
  ext x
  rw [mem_erase,mem_union,mem_ring,mem_ring]
  constructor
  · rintro ⟨hn,hx⟩
    have hd : dist x o ∈ radii P o := mem_radii.2 ⟨x,hx,hn,rfl⟩
    rw [← eq,mem_insert,mem_singleton] at hd
    exact or_iff_not_imp_left.2 fun hh => ⟨hx,hd.resolve_left (fun e => hh ⟨hx,e⟩)⟩
  · rintro (⟨hx,h⟩|⟨hx,h⟩)
    · exact ⟨dist_pos.1 (h.symm ▸ radii_pos hr),hx⟩
    · exact ⟨dist_pos.1 (h.symm ▸ radii_pos hs),hx⟩

end Balanced
end Fishburn.Sharp
