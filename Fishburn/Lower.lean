/-
Uniform lower bound for the least distance count of a nonembeddable polygon.
The first lemma adapts Dwij Mehta's CircleAuxCommon.lean (Apache-2.0, see
RareDistances/LICENSE and NOTICE.md). The changes replace a fixed rare-count
bound by 4(D+1) ≤ 6n. The two families of spectra are counted below.
-/
module

public import Fishburn

@[expose] public section

open Finset RareDistances RareDistances.CircleAux
open scoped Classical Real

namespace RareDistances.CircleAux

theorem common_uniform {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → 4 * (#(distSet A) + 1) ≤ 6 * #A →
      ∀ (o p p' : ℂ) (ρ ρ' : ℝ), p ≠ o → p' ≠ o → 0 < ρ → 0 < ρ' →
      ε * #A ≤ #(ring A o ρ) → ε * #A ≤ #(ring A o ρ') →
      ¬ (dist p o = dist p' o ∧ ρ = ρ') → ¬ (dist p o = ρ' ∧ ρ = dist p' o) →
      (#(lam A o p ρ ∩ lam A o p' ρ') : ℝ) ≤ δ * #A := by
  obtain ⟨c, hc, henr⟩ := ENRElem.enr
  have henr' : ENRWith c := henr
  obtain ⟨N, hN⟩ := numeric hc (ε := ε / 2)
    (η := δ / 32) (by positivity) (by positivity)
  refine ⟨max 4 (max ⌈N⌉₊ ⌈10 / δ⌉₊), ?_⟩
  intro A hA hK o p p' ρ ρ' hp hp' hρ hρ' hr hr' hnd1 hnd2
  have _hA1 : 4 ≤ #A := (le_max_left _ _).trans hA
  have hA2 : N ≤ #A :=
    (Nat.le_ceil N).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hA)
  have hA3 : 10 / δ ≤ #A :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hA)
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
  have dX : #(diffSet X) ≤ 6 * #A := by
    have : #(diffSet X) ≤ 4 * (#(distSet A) + 1) := card_diffSet_angSet_le A hp hρ
    omega
  have dY : #(diffSet Y) ≤ 6 * #A := by
    have : #(diffSet Y) ≤ 4 * (#(distSet A) + 1) := card_diffSet_angSet_le A hp' hρ'
    omega
  have hP : (#(diffSet X) : ℝ) * #(diffSet Y) ≤ 9 * (2 * (#A : ℝ)) ^ 2 := by
    have h1 : (#(diffSet X) : ℝ) ≤ 6 * #A := by exact_mod_cast dX
    have h2 : (#(diffSet Y) : ℝ) ≤ 6 * #A := by exact_mod_cast dY
    calc (#(diffSet X) : ℝ) * #(diffSet Y) ≤ (6 * #A) * (6 * #A) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 9 * (2 * (#A : ℝ)) ^ 2 := by ring
  -- each part is small
  have hpart : ∀ i : Bool × Bool × Bool, (#(part X Y B C r i) : ℝ) ≤ δ / 16 * #A := by
    intro i
    have scale : δ / 16 * #A = δ / 32 * (2 * (#A:ℝ)) := by ring
    rw [scale]
    refine hN (2 * (#A:ℝ)) _ #X #Y (#(diffSet X) * #(diffSet Y)) (by linarith [Nat.cast_nonneg (α := ℝ) #A])
      (by positivity) ?_ ?_ ?_ ?_ (by positivity) hP (part_bound henr' X Y hpc i)
    · rw [cX]; linarith
    · exact_mod_cast (show #X ≤ 2 * #A by omega)
    · rw [cY]; linarith
    · exact_mod_cast (show #Y ≤ 2 * #A by omega)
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
    rw [div_le_iff₀ hδ] at hA3
    linarith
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

end RareDistances.CircleAux

namespace Fishburn

/-- Count one self spectrum per large layer, and the spectra from a pin p
to all the other large layers. All unordered radius pairs are distinct. -/
theorem two_families {A : Finset ℂ} {o p : ℂ} {ε δ : ℝ}
    (hfew : FewCommon A o ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hp : p ∈ A) (hpo : p ≠ o) :
    (#A:ℝ) - (#(ring A o (dist p o)):ℝ)/2 ≤ #(distSet A) + 1 + #(radii A o) * (1 + ε * #A)
      + (2 * (#(radii A o) : ℝ))^2 * (δ * #A) := by
  let R := radii A o
  let a := dist p o
  let L := R.filter (fun r => ε * #A ≤ #(ring A o r))
  let J := L.erase a
  have hL : L ⊆ R := filter_subset _ _
  have hJ : J ⊆ L := erase_subset _ _
  have hrep : ∀ r ∈ R, ∃ q ∈ A, q ≠ o ∧ dist q o = r := fun _ h => mem_radii.1 h
  choose! rep hA hn he using hrep
  let f : ℝ → ℂ × ℝ := fun r => (rep r,r)
  let g : ℝ → ℂ × ℝ := fun r => (p,r)
  let I := L.image f ∪ J.image g
  have fi : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  have gi : Function.Injective g := fun _ _ h => congrArg Prod.snd h
  have dis : Disjoint (L.image f) (J.image g) := by
    refine disjoint_left.2 ?_
    intro z hz hz'
    obtain ⟨r,hr,hf⟩ := mem_image.1 hz
    obtain ⟨s,hs,hg⟩ := mem_image.1 hz'
    have e := hf.trans hg.symm
    have e1 : rep r = p := congrArg Prod.fst e
    have e2 : r = s := congrArg Prod.snd e
    exact (mem_erase.1 hs).1 (e2.symm.trans ((he r (hL hr)).symm.trans (congrArg (fun x => dist x o) e1)))
  have ic : #I ≤ 2 * #R := by
    dsimp [I]
    rw [card_union_of_disjoint dis,card_image_of_injective _ fi,card_image_of_injective _ gi]
    have := card_le_card hJ
    have := card_le_card hL
    omega
  let S := fun z : ℂ × ℝ => lam A o z.1 z.2
  have sub : ∀ z ∈ I, S z ⊆ distSet A := by
    intro z hz
    rcases mem_union.1 hz with hz|hz
    · obtain ⟨r,hr,rfl⟩ := mem_image.1 hz
      exact lam_subset_distSet (hA r (hL hr)) _
    · obtain ⟨r,hr,rfl⟩ := mem_image.1 hz
      exact lam_subset_distSet hp _
  have big : ∀ r ∈ L, ε * #A ≤ #(ring A o r) := fun _ h => (mem_filter.1 h).2
  have mix : ∀ r ∈ L, ∀ s ∈ J, (#(S (f r) ∩ S (g s)) : ℝ) ≤ δ * #A := by
    intro r hr s hs
    have hs' : s ≠ dist p o := (mem_erase.1 hs).1
    have e := he r (hL hr)
    refine hfew (rep r) p r s (hn r (hL hr)) hpo (radii_pos (hL hr))
      (radii_pos (hL (hJ hs))) (big r hr) (big s (hJ hs)) ?_ ?_
    · rintro ⟨e1,e2⟩
      exact hs' (e2.symm.trans (e.symm.trans e1))
    · rintro ⟨e1,e2⟩
      exact hs' (e1.symm.trans (e.trans e2))
  have pair : ∀ z ∈ I, ∀ w ∈ I, z ≠ w → (#(S z ∩ S w) : ℝ) ≤ δ * #A := by
    intro z hz w hw ne
    rcases mem_union.1 hz with hz|hz
    · obtain ⟨r,hr,rfl⟩ := mem_image.1 hz
      rcases mem_union.1 hw with hw|hw
      · obtain ⟨s,hs,rfl⟩ := mem_image.1 hw
        have rs : r ≠ s := fun h => ne (congrArg f h)
        refine hfew (rep r) (rep s) r s (hn _ (hL hr)) (hn _ (hL hs))
          (radii_pos (hL hr)) (radii_pos (hL hs)) (big r hr) (big s hs) ?_ ?_
        · exact fun h => rs h.2
        · exact fun h => rs ((he r (hL hr)).symm.trans h.1)
      · obtain ⟨s,hs,rfl⟩ := mem_image.1 hw
        exact mix r hr s hs
    · obtain ⟨r,hr,rfl⟩ := mem_image.1 hz
      rcases mem_union.1 hw with hw|hw
      · obtain ⟨s,hs,rfl⟩ := mem_image.1 hw
        rw [inter_comm]
        exact mix s hs r hr
      · obtain ⟨s,hs,rfl⟩ := mem_image.1 hw
        have rs : r ≠ s := fun h => ne (congrArg g h)
        refine hfew p p r s hpo hpo (radii_pos (hL (hJ hr))) (radii_pos (hL (hJ hs)))
          (big r (hJ hr)) (big s (hJ hs)) ?_ ?_
        · exact fun h => rs h.2
        · exact fun h => rs (h.2.trans h.1)
  have claim := sum_card_le_card_biUnion_add I S (mul_nonneg hδ (Nat.cast_nonneg _)) pair
  have union_bound : (#(I.biUnion S) : ℝ) ≤ #(distSet A) := by
    exact_mod_cast card_le_card (biUnion_subset.2 sub)
  have loss : (#I:ℝ)^2 * (δ * #A) ≤ (2 * (#R:ℝ))^2 * (δ * #A) := by
    have h : (#I:ℝ) ≤ 2 * (#R:ℝ) := by exact_mod_cast ic
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (by positivity)
  change (∑ z ∈ L.image f ∪ J.image g, (#(S z):ℝ)) ≤ _ at claim
  rw [sum_union dis, sum_image fi.injOn, sum_image gi.injOn] at claim

  let w := fun r => (#(ring A o r) : ℝ)
  have lowself : (∑ r ∈ L, w r) - #L ≤ 2 * ∑ r ∈ L, (#(S (f r)):ℝ) := by
    have h : ∑ r ∈ L, (w r - 1) ≤ ∑ r ∈ L, 2 * (#(S (f r)):ℝ) :=
      sum_le_sum fun r hr => card_ring_sub_one_le A (hn _ (hL hr)) r
    rwa [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at h
  have lowcross : (∑ r ∈ J, w r) ≤ 2 * ∑ r ∈ J, (#(S (g r)):ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun r hr => card_ring_le_of_notMem A hpo ?_
    intro h
    exact (mem_erase.1 hr).1 (mem_ring.1 h).2.symm
  have diff : (∑ r ∈ L, w r) ≤ (∑ r ∈ J, w r) + w a := by
    by_cases ha : a ∈ L
    · exact (sum_erase_add L w ha).ge
    · simp only [J,erase_eq_of_notMem ha]
      exact le_add_of_nonneg_right (by dsimp [w]; positivity)
  have tot : (#A:ℝ) - 1 ≤ ∑ r ∈ R, w r := by
    have e := sum_card_ring A o
    have b := pred_card_le_card_erase (s := A) (a := o)
    have v : #A ≤ (∑ r ∈ R, #(ring A o r)) + 1 := by dsimp [R]; omega
    have h : (#A:ℝ) ≤ (∑ r ∈ R, w r) + 1 := by dsimp [w]; exact_mod_cast v
    linarith
  let omitted := R.filter (fun r => ¬ ε * #A ≤ #(ring A o r))
  have om : ∑ r ∈ omitted, w r ≤ (#R:ℝ) * (ε * #A) := by
    calc
      _ ≤ ∑ _r ∈ omitted, ε * #A := sum_le_sum fun _ hr => (not_le.1 (mem_filter.1 hr).2).le
      _ = (#omitted:ℝ) * (ε * #A) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_filter_le _ _)) (by positivity)
  have split : (∑ r ∈ L, w r) + (∑ r ∈ omitted, w r) = ∑ r ∈ R, w r :=
    sum_filter_add_sum_filter_not _ _ _
  have lc : (#L:ℝ) ≤ #R := Nat.cast_le.2 (card_le_card hL)
  change (#A:ℝ) - w a / 2 ≤ #(distSet A) + 1 + (#R:ℝ) * (1 + ε * #A)
      + (2 * (#R:ℝ))^2 * (δ * #A)
  linarith [Nat.cast_nonneg (α:=ℝ) #R]

end Fishburn

namespace Fishburn

theorem exists_small_pin {A : Finset ℂ} {o : ℂ} {r : ℝ}
    (hr : 0 < r) (hx : (ring A o r).Nonempty)
    (h : ¬ ∀ p ∈ A, p ≠ o → dist p o = r) :
    ∃ p ∈ A, p ≠ o ∧ 2 * #(ring A o (dist p o)) ≤ #A := by
  by_cases small : 2 * #(ring A o r) ≤ #A
  · obtain ⟨p,hp⟩ := hx
    obtain ⟨hpA,he⟩ := mem_ring.1 hp
    exact ⟨p,hpA,dist_pos.1 (he.symm ▸ hr),by rw [he]; exact small⟩
  push Not at h
  obtain ⟨p,hp,hn,hne⟩ := h
  refine ⟨p,hp,hn,?_⟩
  have dis : Disjoint (ring A o r) (ring A o (dist p o)) := by
    intro X h₁ h₂ x hx'
    exact (hne ((mem_ring.1 (h₂ hx')).2.symm.trans (mem_ring.1 (h₁ hx')).2)).elim
  have hsur : #(ring A o r ∪ ring A o (dist p o)) ≤ #A :=
    card_le_card (union_subset (ring_subset _ _ _) (ring_subset _ _ _))
  rw [card_union_of_disjoint dis] at hsur
  omega

theorem star_cost {t n d ε δ ξ M : ℝ}
    (ht : 0 ≤ t) (htM : t ≤ M) (hn : 0 < n)
    (he : 0 ≤ ε) (he' : ε * (M+1) ≤ ξ/4)
    (hd : 0 ≤ δ) (hd' : δ * (M+1)^2 ≤ ξ/16)
    (hc : (3:ℝ)/4 * n ≤ d + 1 + t * (1 + ε*n) + (2*t)^2 * (δ*n))
    (hn' : 4*M+16 ≤ ξ*n) : (3/4-ξ)*n < d := by
  have a : t * ε ≤ ξ/4 := by nlinarith
  have b : (2*t)^2 * δ ≤ ξ/4 := by
    have v := pow_le_pow_left₀ ht (show t ≤ M+1 by linarith) 2
    linarith [mul_le_mul_of_nonneg_right v hd]
  have ce := mul_le_mul_of_nonneg_right a hn.le
  have cd := mul_le_mul_of_nonneg_right b hn.le
  linarith

/-- Any fixed deficit from 3n/4 forces a regular embedding for large n. -/
theorem below_three_quarters (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → StrictConvexPosition (A : Set ℂ) →
      (#(distSet A) : ℝ) ≤ (3/4 - ξ) * #A → RegularSubset A := by
  obtain ⟨c,hc,large⟩ := large_circle
  let M := ⌈2/c⌉₊
  have hm : 2 ≤ ((M:ℝ)+1)*c := by
    have h1 : 2/c ≤ M := Nat.le_ceil _
    rw [div_le_iff₀ hc] at h1
    linarith
  let ε := min c (ξ / (4*((M:ℝ)+1)))
  let δ := min (1 / (8*((M:ℝ)+1)^2)) (ξ / (16*((M:ℝ)+1)^2))
  have hε : 0 < ε := by unfold ε; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hεc : ε ≤ c := min_le_left _ _
  have hεu : ε * ((M:ℝ)+1) ≤ ξ/4 := by
    have h₁ : ε ≤ ξ / (4*((M:ℝ)+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith
  have hδu : δ * ((M:ℝ)+1)^2 ≤ ξ/16 := by
    have h₁ : δ ≤ ξ / (16*((M:ℝ)+1)^2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith
  have hδm : ((M:ℝ)+1)^2 * δ ≤ 1/8 := by
    have h₁ : δ ≤ 1 / (8*((M:ℝ)+1)^2) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith
  obtain ⟨N,hN⟩ := common_uniform hε hδ
  refine ⟨max N (max (4*M+200) ⌈(4*(M:ℝ)+16)/ξ⌉₊),?_⟩
  intro A hn hconv hD
  have h₀ : N ≤ #A := (le_max_left _ _).trans hn
  have h₁ : 4*M+200 ≤ #A := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have h₂ : (4*(M:ℝ)+16)/ξ ≤ #A := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hbig : 4*(M:ℝ)+16 ≤ ξ * #A := by rw [div_le_iff₀ hξ] at h₂; linarith
  have ball : 4 * #(distSet A) + 4*M + 16 ≤ 3 * #A := by
    have v : (4:ℝ) * #(distSet A) + 4*M + 16 ≤ 3 * #A := by linarith
    exact_mod_cast v
  let K := #(distSet A) - #A/2
  have hk : 2 * #(distSet A) ≤ #A + 2*K := by dsimp [K]; omega
  have hkM : 4*K+2*M+2 ≤ #A := by dsimp [K]; omega
  have hk4 : 4*K+8 ≤ #A := by dsimp [K]; omega
  obtain ⟨o,r,hring⟩ := large A (by omega) hconv (by omega)
  have hnR : (0:ℝ) < #A := by exact_mod_cast (show 0 < #A by omega)
  have heavy : 1 < #(ring A o r) := by
    have v : (M:ℝ)+1 ≤ #A := by exact_mod_cast (show M+1 ≤ #A by omega)
    have w := mul_le_mul_of_nonneg_right v hc.le
    change c * #A ≤ (#(ring A o r):ℝ) at hring
    have hh : (1:ℝ) < #(ring A o r) := by linarith
    exact_mod_cast hh
  have hr : 0 < r := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.1 heavy
    have h₁ := (mem_ring.1 hx).2
    have h₂ := (mem_ring.1 hy).2
    by_contra! hle
    have x0 : dist x o = 0 := le_antisymm (by linarith) dist_nonneg
    have y0 : dist y o = 0 := le_antisymm (by linarith) dist_nonneg
    exact ne ((dist_eq_zero.1 x0).trans (dist_eq_zero.1 y0).symm)
  have few : FewCommon A o ε δ := hN A h₀ (by omega) o
  have count : #(radii A o) ≤ M :=
    card_radii_le_of_distinct hk few hr hring hεc hm hδ.le hδm (by omega)
  refine of_concentric (o := o) hconv hk4 hk hr ?_
  by_contra hall
  obtain ⟨p,hp,hpo,small⟩ := exists_small_pin hr (card_pos.1 (by omega)) hall
  have cost₀ := two_families few hε.le hδ.le hp hpo
  have lhs : (3:ℝ)/4 * #A ≤ (#A:ℝ) - (#(ring A o (dist p o)):ℝ)/2 := by
    have s : (2:ℝ) * #(ring A o (dist p o)) ≤ #A := by exact_mod_cast small
    linarith
  have cost := lhs.trans cost₀
  have contra := star_cost (Nat.cast_nonneg _) (Nat.cast_le.2 count) hnR
    hε.le hεu hδ.le hδu cost hbig
  exact (not_lt.2 hD) contra

end Fishburn

#print axioms Fishburn.below_three_quarters
