/-
Fishburn's maximal integer allowance, shown to be defined as intended for
every sufficiently large order, and its asymptotic growth rate.
-/
module

public import Fishburn.Lower
public import Fishburn.Upper

@[expose] public section

open Finset Filter RareDistances
open scoped Classical Topology

namespace Fishburn

/-- Distance counts attained by strictly convex n-point sets that do not
embed into the vertices of any regular polygon. -/
def badCounts (n : ℕ) : Set ℕ :=
  {d | ∃ A : Finset ℂ, #A = n ∧ StrictConvexPosition (A : Set ℂ) ∧ ¬ RegularSubset A ∧
    #(distSet A) = d}

/-- Least distance count where the universal conclusion fails. -/
noncomputable def firstBad (n : ℕ) : ℕ := sInf (badCounts n)

/-- For small n this is a total extension by truncated subtraction.
The characterization below rules out any ambiguity for large n. -/
noncomputable def f (n : ℕ) : ℕ := firstBad n - n/2 - 1

theorem firstBad_bounds {n : ℕ} (hn : 3 ≤ n) :
    firstBad n ∈ badCounts n ∧ firstBad n ≤ (n+1)/2 + ((n+1)/2)/2 := by
  obtain ⟨A,c,hA,ha,hD⟩ := example_bound hn
  have ex : #(distSet A) ∈ badCounts n := ⟨A,c,hA,ha,rfl⟩
  exact ⟨Nat.sInf_mem ⟨_,ex⟩, (Nat.sInf_le ex).trans hD⟩

theorem less_firstBad {n d : ℕ} (hn : 3 ≤ n) :
    d < firstBad n ↔ ∀ A : Finset ℂ, #A = n → StrictConvexPosition (A : Set ℂ) →
      #(distSet A) ≤ d → RegularSubset A := by
  constructor
  · intro hd A c hp hs
    by_contra hbad
    have h : firstBad n ≤ #(distSet A) :=
      Nat.sInf_le (s := badCounts n) ⟨A,c,hp,hbad,rfl⟩
    exact hd.not_ge (h.trans hs)
  · intro h
    by_contra! he
    obtain ⟨A,c,hp,hbad,e⟩ := (firstBad_bounds hn).1
    exact hbad (h A c hp (e.le.trans he))

theorem firstBad_positive : ∃ N : ℕ, ∀ n ≥ N, 3 ≤ n ∧ n/2 < firstBad n := by
  obtain ⟨N,hN⟩ := unbounded 0
  refine ⟨max 3 N, ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  refine ⟨hn3, (less_firstBad hn3).2 ?_⟩
  intro A c hp hs
  exact hN A (by rw [c]; exact (le_max_right _ _).trans hn) hp (by rwa [c,add_zero])

/-- For all sufficiently large n, f n is precisely the largest nonnegative
integer allowance in Fishburn's problem. This includes failure at f n + 1. -/
theorem threshold_characterization :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, k ≤ f n ↔
      ∀ A : Finset ℂ, #A = n → StrictConvexPosition (A : Set ℂ) →
        #(distSet A) ≤ n/2 + k → RegularSubset A := by
  obtain ⟨N,hN⟩ := firstBad_positive
  refine ⟨N, ?_⟩
  intro n hn k
  obtain ⟨h3,hpos⟩ := hN n hn
  rw [← less_firstBad h3]
  unfold f
  omega

theorem firstBad_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (3/4 - ε) * (n:ℝ) < firstBad n := by
  obtain ⟨N,hN⟩ := below_three_quarters ε hε
  refine ⟨max 3 N, ?_⟩
  intro n hn
  have h₁ : 3 ≤ n := (le_max_left _ _).trans hn
  have h₂ : N ≤ n := (le_max_right _ _).trans hn
  obtain ⟨A,c,hp,ha,e⟩ := (firstBad_bounds h₁).1
  by_contra! hle
  exact ha (hN A (by omega) hp (by rwa [e,c]))

/-- The maximal allowance is asymptotic to n/4. -/
theorem threshold_limit :
    Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 (1/4 : ℝ)) := by
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  obtain ⟨N,hN⟩ := firstBad_lower (ε/2) (by positivity)
  obtain ⟨M,hM⟩ := firstBad_positive
  refine ⟨max (max N M) ⌈4/ε⌉₊, ?_⟩
  intro n hn
  have h₁ : N ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have h₂ : M ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have h₃ : 4/ε ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  rw [div_le_iff₀ hε] at h₃
  obtain ⟨h3,hpos⟩ := hM n h₂
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have low := hN n h₁
  have high := (firstBad_bounds h3).2
  have lo : 2 * (firstBad n : ℝ) ≤ 2 * (f n : ℝ) + n + 2 := by
    exact_mod_cast (show 2 * firstBad n ≤ 2 * f n + n + 2 by unfold f; omega)
  have hi : 4 * (f n : ℝ) ≤ n + 3 := by
    exact_mod_cast (show 4 * f n ≤ n + 3 by unfold f; omega)
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hn0]
    linarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hn0]
    linarith

/-- Joint certificate. The displayed characterization uses only Finset, the
ordinary Euclidean metric, convex hulls, and the explicit roots-of-unity test. -/
theorem verified_threshold :
    (∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, k ≤ f n ↔
      ∀ A : Finset ℂ, #A = n →
        (∀ p ∈ (A : Set ℂ), p ∉ convexHull ℝ ((A : Set ℂ) \ {p})) →
        #(A.offDiag.image (fun q => dist q.1 q.2)) ≤ n/2 + k →
        ∃ o a : ℂ, a ≠ 0 ∧ ∃ m : ℕ, 3 ≤ m ∧ ∀ p ∈ A, ((p - o) / a)^m = 1) ∧
    Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 (1/4 : ℝ)) :=
  ⟨threshold_characterization,threshold_limit⟩

end Fishburn

#print axioms Fishburn.threshold_characterization
#print axioms Fishburn.threshold_limit
#print axioms Fishburn.verified_threshold
