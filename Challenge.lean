module

-- Use the same Mathlib imports in both modules so that instance resolution agrees.
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.WellFounded
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Push
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Fishburn's regular-polygon threshold

We identify the Euclidean plane with the complex numbers. All points of a set
in strictly convex position lie outside the convex hull of the remaining points.
Taking the image of off-diagonal pairs counts each distinct length once.
The equation with exponent m places the set among the vertices of a regular
m-gon with centre o and a nonzero complex scale factor a.
-/

@[expose] public section

open Finset
open scoped Classical

namespace Fishburn

set_option exponentiation.threshold 1000

/-- For n at least 10^900 the largest guaranteed allowance over floor(n/2)
is t. The minimum number of distances for failure is d. Precisely the n-point
subsets of the two indicated interlaced rings are extremal counterexamples.
The two rings have the same centre and inner-to-outer radius ratio r.
The numerical cutoff is sufficient and may be far from optimal. -/
theorem polygon_threshold :
    ∀ n : ℕ, 10^900 ≤ n →
      let M := (n+1)/2
      let d := (3*M)/2-1
      let t := M/2 - (if n%2 = 0 then 2 else 1)
      let θ := Real.pi / (M:ℝ)
      let r := if Even M then (Real.cos θ + Real.sqrt ((Real.cos θ)^2+3))/3
        else 2*Real.cos (θ/2)-1
      (∀ k : ℕ, k ≤ t ↔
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
  sorry

/-- Every fixed nonnegative allowance k works for every strictly convex
set of at least max (10^900) (4*k+8) points. -/
theorem unbounded_allowance (k : ℕ) (P : Finset ℂ) (hn : max (10^900) (4*k+8) ≤ #P)
    (hc : ∀ p ∈ (P : Set ℂ), p ∉ convexHull ℝ ((P : Set ℂ) \ {p}))
    (hD : #(P.offDiag.image (fun q => dist q.1 q.2)) ≤ #P/2 + k) :
    ∃ o a : ℂ, a ≠ 0 ∧ ∃ m : ℕ, 3 ≤ m ∧ ∀ p ∈ P, ((p-o)/a)^m = 1 := by
  sorry

end Fishburn
