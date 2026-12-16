/-
A direct statement of the Fishburn threshold, extremizers and sufficient
starting point. The first conjunct includes the quantified maximality
claim; the second includes an explicit existence assertion. The final
conjunct classifies all extremizers up to similarities.
-/
module

public import Fishburn.Finite

@[expose] public section

open Finset RareDistances Fishburn.Sharp Fishburn.Quant
open scoped Classical

namespace Fishburn

set_option exponentiation.threshold 1000

/-- Explicit uniform sufficient threshold in terms of k. -/
theorem effective_unbounded (k : ℕ) (P : Finset ℂ) (hn : max (10^900) (4*k+8) ≤ #P)
    (hc : ∀ p ∈ (P : Set ℂ), p ∉ convexHull ℝ ((P : Set ℂ) \ {p}))
    (hD : #(P.offDiag.image (fun q => dist q.1 q.2)) ≤ #P/2 + k) :
    ∃ o a : ℂ, a ≠ 0 ∧ ∃ m : ℕ, 3 ≤ m ∧ ∀ p ∈ P, ((p-o)/a)^m = 1 := by
  apply lower_at P ((le_max_left _ _).trans hn) hc
  change #(distSet P) ≤ #P/2 + k at hD
  unfold target
  omega

/-- A uniform numerical result. All quantifiers over point sets and
the embedding predicate are expanded. The digit 900 is a sufficient
exponent and is not claimed to be the smallest possible one. -/
theorem verified_effective :
    ∀ n : ℕ, 10^900 ≤ n →
      let M := (n+1)/2
      let d := (3*M)/2-1
      let t := M/2 - (if n%2 = 0 then 2 else 1)
      let θ := Real.pi / (M:ℝ)
      let r := if Even M then (Real.cos θ + Real.sqrt ((Real.cos θ)^2+3))/3
        else 2*Real.cos (θ/2)-1
      (firstBad n = d ∧ f n = t ∧ ∀ k : ℕ, k ≤ t ↔
        ∀ P : Finset ℂ, #P = n →
          (∀ p ∈ (P : Set ℂ), p ∉ convexHull ℝ ((P : Set ℂ) \ {p})) →
          #(P.offDiag.image (fun q => dist q.1 q.2)) ≤ n/2 + k →
          ∃ o a : ℂ, a ≠ 0 ∧ ∃ m : ℕ, 3 ≤ m ∧ ∀ p ∈ P, ((p-o)/a)^m = 1) ∧
      (∃ P : Finset ℂ, #P = n ∧
        (∀ p ∈ (P : Set ℂ), p ∉ convexHull ℝ ((P : Set ℂ) \ {p})) ∧
        (¬ ∃ o a : ℂ, a ≠ 0 ∧ ∃ m : ℕ, 3 ≤ m ∧ ∀ p ∈ P, ((p-o)/a)^m = 1) ∧
        #(P.offDiag.image (fun q => dist q.1 q.2)) = d) ∧
      (∀ P : Finset ℂ, #P = n →
        (((∀ p ∈ (P : Set ℂ), p ∉ convexHull ℝ ((P : Set ℂ) \ {p})) ∧
          (¬ ∃ o a : ℂ, a ≠ 0 ∧ ∃ m : ℕ, 3 ≤ m ∧ ∀ p ∈ P, ((p-o)/a)^m = 1) ∧
          #(P.offDiag.image (fun q => dist q.1 q.2)) = d) ↔
        ∃ o a : ℂ, a ≠ 0 ∧ ∀ p ∈ P, ((p-o)/a)^M = 1 ∨
          (((p-o)/a)/(r:ℂ))^M = -1)) := by
  intro n hn M d t θ r
  have eq : firstBad n = d := first_at hn
  have large : 3 ≤ n := by omega
  have formula : f n = t := by
    rw [f,eq]
    unfold t d M
    split <;> omega
  refine ⟨⟨eq,formula,?_⟩,?_,?_⟩
  · intro k
    refine Iff.trans ?_ (less_firstBad (d := n/2+k) large)
    rw [eq]
    unfold t d M
    split <;> omega
  · obtain ⟨P,c,hc,hb,he⟩ := (firstBad_bounds large).1
    exact ⟨P,c,hc,hb,he.trans eq⟩
  · intro P c
    subst n
    exact (model_at P hn).trans (model_explicit (by omega))

end Fishburn

#print axioms Fishburn.effective_unbounded
#print axioms Fishburn.verified_effective
