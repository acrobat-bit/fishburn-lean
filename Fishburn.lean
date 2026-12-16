/-
Fishburn's unboundedness question for strictly convex planar point sets.
The conclusion is stated directly in terms of a threshold k, avoiding
the need for a convention for f(n) at small orders.
-/
module

public import Fishburn.Matching
public import Fishburn.Orbit
public import Fishburn.Radial

@[expose] public section

open Finset RareDistances
open scoped Classical

namespace Fishburn

/-- For every prescribed additive allowance, all sufficiently large strictly
convex sets of that many distinct distances above floor(n/2), or fewer, are
contained in the vertices of a regular polygon. -/
theorem unbounded (k : ℕ) :
    ∃ N : ℕ, ∀ A : Finset ℂ, N ≤ #A → StrictConvexPosition (A : Set ℂ) →
      #(distSet A) ≤ #A/2 + k → RegularSubset A := by
  obtain ⟨c,hc,large⟩ := large_circle
  obtain ⟨n₀,h₀⟩ := CircleAux.concentration_of_few_distances k hc
  refine ⟨max n₀ (4*k+200),?_⟩
  intro A hn hA hD
  have h1 : n₀ ≤ #A := le_trans (le_max_left _ _) hn
  have h2 : 4*k+200 ≤ #A := le_trans (le_max_right _ _) hn
  obtain ⟨o,r,hr⟩ := large A (by omega) hA (by omega)
  have bound : 2 * #(distSet A) ≤ #A + 2*k := by omega
  obtain ⟨hrpos,hall⟩ := h₀ A h1 bound o r hr
  exact of_concentric hA (by omega) bound hrpos hall

/-- The same theorem with the key definitions expanded. A complex number is a
point of the Euclidean plane. Multiplying the mth roots of unity by a nonzero
a and adding o gives exactly the vertices of a regular m-gon. -/
theorem fishburn_explicit :
    ∀ k : ℕ, ∃ N : ℕ, ∀ A : Finset ℂ, N ≤ #A →
      (∀ p ∈ (A : Set ℂ), p ∉ convexHull ℝ ((A : Set ℂ) \ {p})) →
      #(A.offDiag.image (fun q => dist q.1 q.2)) ≤ #A/2 + k →
      ∃ o a : ℂ, a ≠ 0 ∧ ∃ m : ℕ, 3 ≤ m ∧ ∀ p ∈ A, ((p - o) / a)^m = 1 :=
  unbounded

end Fishburn

#print axioms Fishburn.fishburn_explicit
