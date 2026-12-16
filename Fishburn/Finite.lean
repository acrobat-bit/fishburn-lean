/-
An explicit cut-off for the two-layer structure and the sharp threshold.
The numerical estimates use |P| ≥ 10^900. No claim of optimality is made
for this sufficient condition.
-/
module

public import Fishburn.Heavy
public import Fishburn.Incidence
public import Fishburn.Shape

@[expose] public section

open Finset RareDistances RareDistances.CircleAux Fishburn.Sharp
open scoped Classical Real

namespace Fishburn.Quant

set_option exponentiation.threshold 1000

theorem few_large {P : Finset ℂ} {o : ℂ} (h : FewCommon P o tiny overlap) :
    FewCommon P o (499/1000) (1/1000) := by
  intro p p' r s hp hp' hr hs h₁ h₂ ne ne'
  have le : tiny * #P ≤ (499/1000:ℝ) * #P :=
    mul_le_mul_of_nonneg_right (by norm_num [tiny]) (by positivity)
  exact (h p p' r s hp hp' hr hs (le.trans h₁) (le.trans h₂) ne ne').trans
    (mul_le_mul_of_nonneg_right (by norm_num [overlap]) (by positivity))

theorem balance_at (P : Finset ℂ) (hn : 10^900 ≤ #P)
    (hconv : StrictConvexPosition (P : Set ℂ)) (hD : 4 * #(distSet P) ≤ 3 * #P) :
    ∃ o : ℂ, Balanced P o := by
  let c : ℝ := 1/10^105
  let M : ℕ := 2*10^105
  let ε := tiny
  let δ := overlap
  have hε : 0 < ε := tiny_pos
  have hδ : 0 < δ := overlap_pos
  have hm : 2 ≤ ((M:ℝ)+1)*c := by norm_num [M,c]
  have hεc : ε ≤ c := by norm_num [ε,tiny,c]
  have hεu : ε * ((M:ℝ)+1) ≤ 1/100000 := by norm_num [M,ε,tiny]
  have hδu : δ * ((M:ℝ)+1)^2 ≤ 1/100000 := by norm_num [M,δ,overlap]
  have hδm : ((M:ℝ)+1)^2 * δ ≤ 1/8 := by linarith
  have h₂ : 100000*(M+1) ≤ #P := (by norm_num [M] : 100000*(M+1) ≤ 10^900).trans hn
  obtain ⟨o,r,h⟩ := big_circle P ((by norm_num : 10^106 ≤ (10:ℕ)^900).trans hn) hconv hD
  change #P ≤ 10^105 * #(ring P o r) at h
  have hring : c * #P ≤ (#(ring P o r):ℝ) := by
    rw [show c = (1:ℝ)/10^105 from rfl,one_div,inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast h
  have heavy : 1 < #(ring P o r) := by omega
  have hr : 0 < r := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.1 heavy
    have h₃ := (mem_ring.1 hx).2
    have h₄ := (mem_ring.1 hy).2
    by_contra! hle
    have x0 : dist x o = 0 := le_antisymm (by linarith) dist_nonneg
    have y0 : dist y o = 0 := le_antisymm (by linarith) dist_nonneg
    exact ne ((dist_eq_zero.1 x0).trans (dist_eq_zero.1 y0).symm)
  have few : FewCommon P o ε δ := common P hn hD o
  have hk : 2 * #(distSet P) ≤ #P + 2*(#P/4+1) := by omega
  have count : #(radii P o) ≤ M :=
    card_radii_le_of_distinct hk few hr hring hεc hm hδ.le hδm (by omega)
  refine ⟨o,by omega,hconv,hD,few_large few,?_⟩
  intro s hs
  obtain ⟨p,hp,hpo,rfl⟩ := mem_radii.1 hs
  have cost := two_families few hε.le hδ.le hp hpo
  have bound : (4:ℝ) * #(distSet P) ≤ 3 * #P := by exact_mod_cast hD
  have size : 100000 * ((M:ℝ)+1) ≤ #P := by exact_mod_cast h₂
  exact_mod_cast mass_numeric (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_le.2 count)
    hε.le hεu hδ.le hδu size bound cost

theorem lower_at (P : Finset ℂ) (hn : 10^900 ≤ #P)
    (hc : StrictConvexPosition (P : Set ℂ))
    (hD : #(distSet P) < target ((#P+1)/2)) : RegularSubset P := by
  have dh := hD
  unfold target at dh
  obtain ⟨o,b⟩ := balance_at P hn hc (by omega)
  have big := b.size
  by_cases h : 1 < #(radii P o)
  · obtain ⟨l⟩ := layers_of_two b h
    exact (hD.not_ge l.sharp_lower).elim
  · obtain ⟨r,hr,hall⟩ := one_layer b (not_lt.1 h)
    exact one_circle hc (by omega) (by omega) hr hall

theorem first_at {n : ℕ} (hn : 10^900 ≤ n) : firstBad n = target ((n+1)/2) := by
  obtain ⟨P,c,hc,hbad,hD⟩ := construction (show 7 ≤ n by omega)
  have hi : firstBad n ≤ #(distSet P) := Nat.sInf_le (s := badCounts n) ⟨P,c,hc,hbad,rfl⟩
  refine le_antisymm (hi.trans hD) ?_
  obtain ⟨Q,cq,hq,hb,e⟩ := (firstBad_bounds (show 3 ≤ n by omega)).1
  by_contra! lt
  exact hb (lower_at Q (by omega) hq (by rw [cq,e];exact lt))

theorem model_at (P : Finset ℂ) (hn : 10^900 ≤ #P) :
    (StrictConvexPosition (P : Set ℂ) ∧ ¬ RegularSubset P ∧
      #(distSet P) = target ((#P+1)/2)) ↔ Model P ((#P+1)/2) := by
  constructor
  · rintro ⟨hc,hnr,hD⟩
    obtain ⟨o,b⟩ := balance_at P hn hc (by rw [hD];unfold target;omega)
    exact necessary b hnr hD.le
  · intro mod
    obtain ⟨hc,bad,hD⟩ := sufficient (by omega) mod
    exact ⟨hc,bad,le_antisymm hD (not_lt.1 fun lt => bad (lower_at P hn hc lt))⟩

end Fishburn.Quant

#print axioms Fishburn.Quant.first_at
#print axioms Fishburn.Quant.model_at
