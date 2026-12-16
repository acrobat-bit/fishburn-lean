/-
The exact eventual integer formula. A direct statement about all polygons
and a witness for each n are included, so this theorem does not depend on
any convention about the extremal function at small orders.
-/
module

public import Fishburn.Limit
public import Fishburn.Construction
public import Fishburn.SharpLower

@[expose] public section

open Finset RareDistances Fishburn.Sharp
open scoped Classical

namespace Fishburn

theorem eventual_firstBad : ∃ n₀ : ℕ, ∀ n ≥ n₀, firstBad n = target ((n+1)/2) := by
  obtain ⟨m,hm⟩ := below_target
  refine ⟨max 7 m,?_⟩
  intro n hn
  have big : 7 ≤ n := (le_max_left _ _).trans hn
  have lower : m ≤ n := (le_max_right _ _).trans hn
  obtain ⟨P,c,hc,hbad,hD⟩ := construction big
  have hi : firstBad n ≤ #(distSet P) := Nat.sInf_le (s := badCounts n) ⟨P,c,hc,hbad,rfl⟩
  refine le_antisymm (hi.trans hD) ?_
  obtain ⟨Q,cq,hq,hb,e⟩ := (firstBad_bounds (show 3 ≤ n by omega)).1
  by_contra! lt
  exact hb (hm Q (by omega) hq (by rw [cq,e];exact lt))

/-- For all sufficiently large M the exact two formulas hold together. -/
theorem eventual_formula :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, f (2*M) = M/2 - 2 ∧ f (2*M-1) = M/2 - 1 := by
  obtain ⟨n₀,hn⟩ := eventual_firstBad
  refine ⟨n₀+7,?_⟩
  intro M hM
  unfold f
  rw [hn (2*M) (by omega),hn (2*M-1) (by omega)]
  unfold target
  omega

/-- The minimum possible number of distinct distances among all n-point
strictly convex nonembeddable polygons is exactly ⌊3⌈n/2⌉/2⌋−1.
Both the sharp bound and attainment are part of the conclusion. -/
theorem verified_exact :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ P : Finset ℂ, #P = n →
        (∀ p ∈ (P : Set ℂ), p ∉ convexHull ℝ ((P : Set ℂ) \ {p})) →
        #(P.offDiag.image (fun q => dist q.1 q.2)) < (3*((n+1)/2))/2-1 →
        ∃ o a : ℂ, a ≠ 0 ∧ ∃ m : ℕ, 3 ≤ m ∧ ∀ p ∈ P, ((p-o)/a)^m = 1) ∧
      (∃ P : Finset ℂ, #P = n ∧
        (∀ p ∈ (P : Set ℂ), p ∉ convexHull ℝ ((P : Set ℂ) \ {p})) ∧
        (¬ ∃ o a : ℂ, a ≠ 0 ∧ ∃ m : ℕ, 3 ≤ m ∧ ∀ p ∈ P, ((p-o)/a)^m = 1) ∧
        #(P.offDiag.image (fun q => dist q.1 q.2)) = (3*((n+1)/2))/2-1) ∧
      f n = ((n+1)/2)/2 - (if n%2 = 0 then 2 else 1) := by
  obtain ⟨m,hm⟩ := eventual_firstBad
  refine ⟨max 7 m,?_⟩
  intro n hn
  have big : 7 ≤ n := (le_max_left _ _).trans hn
  have eq := hm n ((le_max_right _ _).trans hn)
  have h3 : 3 ≤ n := by omega
  refine ⟨?_,?_,?_⟩
  · intro P c hc hD
    have lt : #(distSet P) < firstBad n := by rw [eq]; exact hD
    exact (less_firstBad h3).1 lt P c hc le_rfl
  · obtain ⟨P,c,hc,hbad,hD⟩ := (firstBad_bounds h3).1
    exact ⟨P,c,hc,hbad,hD.trans eq⟩
  · unfold f
    rw [eq]
    unfold target
    split <;> omega

end Fishburn

#print axioms Fishburn.eventual_firstBad
#print axioms Fishburn.eventual_formula
#print axioms Fishburn.verified_exact
