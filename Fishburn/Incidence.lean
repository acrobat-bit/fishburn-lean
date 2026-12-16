/-
Explicit overlap bound for two different pairs of radii. The reduction to
eight convex/concave pieces and the constant 16 adapt Dwij Mehta's
CircleAuxCommon.lean and ENRElem.lean (Apache-2.0, RareDistances/LICENSE).
We keep |X||Y| on both sides before cubing, saving four powers of the
inverse density in the lower bound on n.
-/
module

public import Fishburn.Balance

@[expose] public section

open Finset RareDistances RareDistances.CircleAux
open scoped Classical Real

namespace Fishburn.Quant

noncomputable def tiny : ℝ := 1 / 10^111
noncomputable def overlap : ℝ := 1 / 10^216

theorem tiny_pos : 0 < tiny := by unfold tiny; positivity
theorem overlap_pos : 0 < overlap := by unfold overlap; positivity

theorem enr16 : ENRWith 16 := by
  intro f s hf _ X Y U V SX SY hSX hSY
  rcases hf with hf | hf
  · exact ENRElem.enr_convex hf X Y U V SX SY hSX hSY
  · have hf' : StrictConvexOn ℝ s (-f) := neg_strictConvexOn_iff.2 hf
    have key := ENRElem.enr_convex hf' X (Y.image Neg.neg) U (V.image Neg.neg)
      SX (SY.image Neg.neg) hSX (by
        intro y hy v hv
        obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
        obtain ⟨v', hv', rfl⟩ := mem_image.1 hv
        exact mem_image.2 ⟨y' + v', hSY _ hy' _ hv', by ring⟩)
    have hfilter : (X.filter fun x => x ∈ s ∧ (-f) x ∈ Y.image Neg.neg) =
        X.filter fun x => x ∈ s ∧ f x ∈ Y := by
      refine filter_congr fun x _ => ?_
      simp only [Pi.neg_apply, mem_image, neg_inj, exists_eq_right]
    rw [hfilter, card_image_of_injective _ neg_injective,
      card_image_of_injective _ neg_injective] at key
    exact key

/-- Z is the product of the two layer sizes, P the product of the sizes
of their ordinary angle difference sets. -/
theorem incidence {n T Z P ε δ : ℝ} (hn : 0 < n) (hε : 0 < ε) (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (hl : 256 ≤ (δ/512)^3 * ε^2 * n)
    (hz : (ε*n)^2 ≤ Z) (hz' : Z ≤ n^2)
    (hp : 0 ≤ P) (hp' : P ≤ 16*n^2)
    (main : T*Z ≤ 16 * ((P*Z)^((2:ℝ)/3) + P + Z)) :
    T ≤ δ/16*n := by
  let t := δ/512
  have ht : 0 < t := by unfold t; positivity
  have hz0 : 0 < Z := lt_of_lt_of_le (by positivity) hz
  have bound : 256*n ≤ t^3 * Z := by
    calc
      _ ≤ (t^3 * ε^2 * n)*n := mul_le_mul_of_nonneg_right hl hn.le
      _ = t^3 * (ε*n)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)
  have hi : (P*Z)^((2:ℝ)/3) ≤ t*n*Z := by
    apply rpow_two_thirds_le (by positivity) (by positivity)
    calc
      _ ≤ (16*n^2 * Z)^2 := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hp' hz0.le) 2
      _ = 256*n * (n^3*Z^2) := by ring
      _ ≤ t^3 * Z * (n^3*Z^2) := mul_le_mul_of_nonneg_right bound (by positivity)
      _ = _ := by ring
  have aux : t^3 ≤ t := by
    have h1 : t ≤ 1 := by unfold t; linarith
    simpa using pow_le_pow_of_le_one ht.le h1 (show 1 ≤ (3:ℕ) by decide)
  have lo : P + Z ≤ t*n*Z := by
    calc
      _ ≤ 256*n*n := by nlinarith [sq_nonneg n]
      _ ≤ t^3 * Z * n := mul_le_mul_of_nonneg_right bound hn.le
      _ ≤ t * Z * n := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right aux hz0.le) hn.le
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ hz0
  unfold t at hi lo
  linarith

set_option exponentiation.threshold 1000 in
theorem common (A : Finset ℂ) (hA : 10^900 ≤ #A) (hD : 4 * #(distSet A) ≤ 3 * #A)
    (o : ℂ) : FewCommon A o tiny overlap := by
  let δ := overlap
  have hδ : 0 < δ := overlap_pos
  have hn : (10:ℝ)^900 ≤ #A := by exact_mod_cast hA
  have hn0 : (0:ℝ) < #A := lt_of_lt_of_le (by positivity) hn
  have hl : 256 ≤ (δ/512)^3 * tiny^2 * #A := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity))
    norm_num [δ,overlap,tiny]
  intro p p' ρ ρ' hp hp' hρ hρ' hr hr' hnd1 hnd2
  have hσ : 0 < dist p o := dist_pos.2 hp
  have hσ' : 0 < dist p' o := dist_pos.2 hp'
  set B := Bc (dist p o) ρ (dist p' o) ρ' with hBdef
  set C := Cc (dist p o) ρ (dist p' o) ρ' with hCdef
  set X := angSet A o p ρ with hX
  set Y := angSet A o p' ρ' with hY
  have hB : 0 < B := by rw [hBdef]; unfold Bc; positivity
  have hdeg : ¬ (B = 1 ∧ C = 0) := nondeg hσ hρ hσ' hρ' hnd1 hnd2
  obtain ⟨r, hL, hR⟩ := exists_split hB hdeg
  have hpc : ∀ b, StrictConvexOn ℝ (pc B C r b) (F B C) ∨
      StrictConcaveOn ℝ (pc B C r b) (F B C) := by
    intro b
    cases b
    · exact hR
    · exact hL
  -- sizes
  have cX : #X = #(ring A o ρ) := card_angSet A hp ρ
  have cY : #Y = #(ring A o ρ') := card_angSet A hp' ρ'
  have cX' : #X ≤ #A := cX ▸ card_le_card (ring_subset A o ρ)
  have cY' : #Y ≤ #A := cY ▸ card_le_card (ring_subset A o ρ')
  have dX : #(diffSet X) ≤ 4 * #A := by
    have : #(diffSet X) ≤ 4 * (#(distSet A) + 1) := card_diffSet_angSet_le A hp hρ
    omega
  have dY : #(diffSet Y) ≤ 4 * #A := by
    have : #(diffSet Y) ≤ 4 * (#(distSet A) + 1) := card_diffSet_angSet_le A hp' hρ'
    omega
  have hP : (#(diffSet X) : ℝ) * #(diffSet Y) ≤ 16 * (#A:ℝ)^2 := by
    exact_mod_cast (Nat.mul_le_mul dX dY).trans_eq (show 4*#A*(4*#A) = 16*#A^2 by ring)
  have hz : (tiny * #A)^2 ≤ (#X:ℝ) * #Y := by
    rw [sq,cX,cY]
    have := tiny_pos
    exact mul_le_mul hr hr' (by positivity) (by positivity)
  have hz' : (#X:ℝ) * #Y ≤ (#A:ℝ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul cX' cY'
  have hpart : ∀ i : Bool × Bool × Bool, (#(part X Y B C r i) : ℝ) ≤ δ / 16 * #A := by
    intro i
    exact incidence hn0 tiny_pos hδ (by norm_num [δ,overlap]) hl hz hz'
      (by positivity) hP (part_bound enr16 X Y hpc i)
  have hsum : ((∑ i : Bool × Bool × Bool, #(part X Y B C r i) : ℕ) : ℝ) ≤ δ / 2 * #A := by
    push_cast
    calc ∑ i : Bool × Bool × Bool, (#(part X Y B C r i) : ℝ)
        ≤ ∑ _i : Bool × Bool × Bool, δ / 16 * #A := sum_le_sum fun i _ => hpart i
      _ = δ / 2 * #A := by
        rw [sum_const, card_univ]
        simp only [Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
        push_cast
        ring
  have h5 : (5 : ℝ) ≤ δ / 2 * #A := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity))
    norm_num [δ,overlap]
  have hcand : (#(cand X Y B C) : ℝ) ≤ 5 + δ / 2 * #A := by
    have := card_cand_le X Y hB C r
    have h' : (#(cand X Y B C) : ℝ) ≤
        ((5 + ∑ i : Bool × Bool × Bool, #(part X Y B C r i) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h' hsum
    linarith
  have hfinal : (#(lam A o p ρ ∩ lam A o p' ρ') : ℝ) ≤ #(cand X Y B C) := by
    exact_mod_cast (card_le_card (lam_inter_subset A hp hp' hρ hρ')).trans card_image_le
  linarith

end Fishburn.Quant

#print axioms Fishburn.Quant.common
