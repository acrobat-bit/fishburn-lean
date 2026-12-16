/-
Lemma 3.1 (No heavy circle).
-/
module

public import RareDistances.CircleAuxMain

@[expose] public section

open Finset

namespace RareDistances

open scoped Classical

/-- **Lemma 3.1.** For fixed `K` and `c > 0`, if `A` is large and has at most `K` rare
distances, then no circle contains `c · #A` points of `A`. -/
theorem no_heavy_circle (K : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K →
      ∀ (z : ℂ) (ρ : ℝ), (#(A.filter fun p => dist p z = ρ) : ℝ) < c * #A :=
  CircleAux.no_heavy_circle K hc

end RareDistances
