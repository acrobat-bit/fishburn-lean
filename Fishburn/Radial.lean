/-
Derived from Dwij Mehta's erdos-132, revision 83ad87b6d1ca47cb606b9518ca75f7042833d17f,
part-2/lean/RareDistances/CircleAuxCommon.lean and CircleAuxMain.lean.
Licensed under Apache-2.0, see ../RareDistances/LICENSE and ../NOTICE.md.
Modified for this project. Use a direct bound on the total number of distances,
instead of the stronger hypothesis on the number of low-multiplicity distances.
Conclude concentration on one circle apart from its possible center.
-/
module

public import RareDistances.CircleAuxMain

@[expose] public section

open Finset
open scoped Classical Real
namespace RareDistances.CircleAux

theorem card_lam_inter_le_of_distinct (K : ℕ) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → 2 * #(distSet A) ≤ #A + 2 * K →
      ∀ (o p p' : ℂ) (ρ ρ' : ℝ), p ≠ o → p' ≠ o → 0 < ρ → 0 < ρ' →
      ε * #A ≤ #(ring A o ρ) → ε * #A ≤ #(ring A o ρ') →
      ¬ (dist p o = dist p' o ∧ ρ = ρ') → ¬ (dist p o = ρ' ∧ ρ = dist p' o) →
      (#(lam A o p ρ ∩ lam A o p' ρ') : ℝ) ≤ δ * #A := by
  obtain ⟨c, hc, henr⟩ := ENRElem.enr
  have henr' : ENRWith c := henr
  obtain ⟨N, hN⟩ := numeric hc hε (η := δ / 16) (by positivity)
  refine ⟨max (4 * K + 4) (max ⌈N⌉₊ ⌈10 / δ⌉₊), ?_⟩
  intro A hA hK o p p' ρ ρ' hp hp' hρ hρ' hr hr' hnd1 hnd2
  have hA1 : 4 * K + 4 ≤ #A := (le_max_left _ _).trans hA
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
  have dX : #(diffSet X) ≤ 3 * #A := by
    have : #(diffSet X) ≤ 4 * (#(distSet A) + 1) := card_diffSet_angSet_le A hp hρ
    omega
  have dY : #(diffSet Y) ≤ 3 * #A := by
    have : #(diffSet Y) ≤ 4 * (#(distSet A) + 1) := card_diffSet_angSet_le A hp' hρ'
    omega
  have hP : (#(diffSet X) : ℝ) * #(diffSet Y) ≤ 9 * (#A : ℝ) ^ 2 := by
    have h1 : (#(diffSet X) : ℝ) ≤ 3 * #A := by exact_mod_cast dX
    have h2 : (#(diffSet Y) : ℝ) ≤ 3 * #A := by exact_mod_cast dY
    calc (#(diffSet X) : ℝ) * #(diffSet Y) ≤ (3 * #A) * (3 * #A) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 9 * (#A : ℝ) ^ 2 := by ring
  -- each part is small
  have hpart : ∀ i : Bool × Bool × Bool, (#(part X Y B C r i) : ℝ) ≤ δ / 16 * #A := by
    intro i
    refine hN #A _ #X #Y (#(diffSet X) * #(diffSet Y)) hA2 (by positivity) ?_ ?_ ?_ ?_
      (by positivity) hP (part_bound henr' X Y hpc i)
    · rw [cX]; exact hr
    · exact_mod_cast cX'
    · rw [cY]; exact hr'
    · exact_mod_cast cY'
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

theorem claim_sum_of_distinct {A : Finset ℂ} {K : ℕ} (hK : 2 * #(distSet A) ≤ #A + 2 * K)
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (S : ι → Finset ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hS : ∀ i ∈ I, S i ⊆ distSet A)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (#(S i ∩ S j) : ℝ) ≤ t) :
    (∑ i ∈ I, (#(S i) : ℝ)) ≤ (#A : ℝ) / 2 + K + (#I : ℝ) ^ 2 * t := by
  have h1 := sum_card_le_card_biUnion_add I S ht h
  have h2 : #(I.biUnion S) ≤ #(distSet A) := card_le_card (biUnion_subset.2 hS)
  have h4 : 2 * #(I.biUnion S) ≤ #A + 2 * K := by omega
  have h5 : (2 : ℝ) * #(I.biUnion S) ≤ #A + 2 * K := by exact_mod_cast h4
  linarith

theorem card_radii_le_of_distinct {A : Finset ℂ} {K M : ℕ} {o : ℂ} {c ε δ ρ₁ : ℝ} (hK : 2 * #(distSet A) ≤ #A + 2 * K)
    (hfew : FewCommon A o ε δ) (hρ₁ : 0 < ρ₁)
    (hring : c * #A ≤ #(ring A o ρ₁)) (hεc : ε ≤ c) (hM : 2 ≤ ((M : ℝ) + 1) * c)
    (hδ0 : 0 ≤ δ) (hδ : ((M : ℝ) + 1) ^ 2 * δ ≤ 1 / 8) (hn : 8 * K + 4 * M + 4 < 3 * #A) :
    #(radii A o) ≤ M := by
  by_contra hcon
  obtain ⟨R', hR', hcard⟩ := exists_subset_card_eq (show M + 1 ≤ #(radii A o) by omega)
  have hAne : A.Nonempty := card_pos.1 (by omega)
  have hn0 : (0 : ℝ) < #A := by exact_mod_cast card_pos.2 hAne
  have hrep : ∀ ρ ∈ radii A o, ∃ q, q ∈ A ∧ q ≠ o ∧ dist q o = ρ := fun ρ hρ => mem_radii.1 hρ
  choose! rep hrepA hrepo hrepd using hrep
  have hring₁ : ε * #A ≤ #(ring A o ρ₁) :=
    (mul_le_mul_of_nonneg_right hεc hn0.le).trans hring
  have hpair : ∀ ρ ∈ R', ∀ ρ' ∈ R', ρ ≠ ρ' →
      (#(lam A o (rep ρ) ρ₁ ∩ lam A o (rep ρ') ρ₁) : ℝ) ≤ δ * #A := by
    intro ρ hρ ρ' hρ' hne
    have hρr := hR' hρ
    have hρr' := hR' hρ'
    refine hfew (rep ρ) (rep ρ') ρ₁ ρ₁ (hrepo ρ hρr) (hrepo ρ' hρr') hρ₁ hρ₁ hring₁ hring₁
      ?_ ?_
    · rintro ⟨h1, -⟩
      rw [hrepd ρ hρr, hrepd ρ' hρr'] at h1
      exact hne h1
    · rintro ⟨h1, h2⟩
      rw [hrepd ρ hρr] at h1
      rw [hrepd ρ' hρr'] at h2
      exact hne (h1.trans h2)
  have hclaim := claim_sum_of_distinct hK R' (fun ρ => lam A o (rep ρ) ρ₁) (mul_nonneg hδ0 hn0.le)
    (fun ρ hρ => lam_subset_distSet (hrepA ρ (hR' hρ)) _) hpair
  have hlow : ∀ ρ ∈ R', (c * #A - 1) / 2 ≤ (#(lam A o (rep ρ) ρ₁) : ℝ) := by
    intro ρ hρ
    have := card_ring_sub_one_le A (hrepo ρ (hR' hρ)) ρ₁
    linarith
  have hsum : (#R' : ℝ) * ((c * #A - 1) / 2) ≤ ∑ ρ ∈ R', (#(lam A o (rep ρ) ρ₁) : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hlow
  rw [hcard] at hsum hclaim
  push_cast at hsum hclaim
  have h1 : ((M : ℝ) + 1) ^ 2 * (δ * (#A : ℝ)) ≤ 1 / 8 * (#A : ℝ) := by
    calc ((M : ℝ) + 1) ^ 2 * (δ * (#A : ℝ)) = (((M : ℝ) + 1) ^ 2 * δ) * (#A : ℝ) := by ring
      _ ≤ 1 / 8 * (#A : ℝ) := mul_le_mul_of_nonneg_right hδ hn0.le
  have h2 : 2 * (#A : ℝ) ≤ ((M : ℝ) + 1) * c * #A := mul_le_mul_of_nonneg_right hM hn0.le
  have h3 : (8 * K + 4 * M + 4 : ℝ) < 3 * #A := by exact_mod_cast hn
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h4 : ((M : ℝ) + 1) * ((c * #A - 1) / 2) =
      (((M : ℝ) + 1) * c * #A - ((M : ℝ) + 1)) / 2 := by ring
  rw [h4] at hsum
  linarith

theorem all_on_ring_of_distinct {A : Finset ℂ} {K M : ℕ} {o : ℂ} {c ε δ ρ₁ : ℝ} (hK : 2 * #(distSet A) ≤ #A + 2 * K)
    (hfew : FewCommon A o ε δ) (hρ₁ : 0 < ρ₁)
    (hring : c * #A ≤ #(ring A o ρ₁)) (hrad : #(radii A o) ≤ M) (hε0 : 0 ≤ ε) (hεc : ε ≤ c)
    (hε : ε * (4 * ((M : ℝ) + 1)) = c) (hδ0 : 0 ≤ δ) (hδ : ((M : ℝ) + 1) ^ 2 * δ ≤ c / 8)
    (hn : (4 * K + 2 * M + 2 : ℝ) < c * #A) :
    ∀ q ∈ A, q ≠ o → dist q o = ρ₁ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p₂, hp₂A, hp₂o, hp₂ρ⟩ := hcon
  have hAne : A.Nonempty := ⟨p₂, hp₂A⟩
  have hn0 : (0 : ℝ) < #A := by exact_mod_cast card_pos.2 hAne
  have hrep : ∀ ρ ∈ radii A o, ∃ q, q ∈ A ∧ q ≠ o ∧ dist q o = ρ := fun ρ hρ => mem_radii.1 hρ
  choose! rep hrepA hrepo hrepd using hrep
  set Large := (radii A o).filter fun ρ => ε * #A ≤ #(ring A o ρ) with hLarge
  have hLsub : Large ⊆ radii A o := filter_subset _ _
  have hLcard : #Large ≤ M := (card_le_card hLsub).trans hrad
  set g : ℝ → ℂ × ℝ := fun ρ => (rep ρ, ρ) with hg
  have hginj : Function.Injective g := fun a b h => congrArg Prod.snd h
  have hnotin : (p₂, ρ₁) ∉ Large.image g := by
    intro hmem
    obtain ⟨ρ, hρ, e⟩ := mem_image.1 hmem
    have e1 : rep ρ = p₂ := congrArg Prod.fst e
    have e2 : ρ = ρ₁ := congrArg Prod.snd e
    exact hp₂ρ (by rw [← e1, hrepd ρ (hLsub hρ), e2])
  have hIcard : (#(insert (p₂, ρ₁) (Large.image g)) : ℝ) ≤ M + 1 := by
    have h1 : #(insert (p₂, ρ₁) (Large.image g)) ≤ M + 1 := by
      rw [card_insert_of_notMem hnotin, card_image_of_injective _ hginj]
      omega
    exact_mod_cast h1
  have hIA : ∀ i ∈ insert (p₂, ρ₁) (Large.image g), i.1 ∈ A := by
    intro i hi
    rcases mem_insert.1 hi with rfl | hi
    · exact hp₂A
    · obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 hi
      exact hrepA ρ (hLsub hρ)
  have hring₁ : ε * #A ≤ #(ring A o ρ₁) :=
    (mul_le_mul_of_nonneg_right hεc hn0.le).trans hring
  have hmix : ∀ ρ ∈ Large, (#(lam A o p₂ ρ₁ ∩ lam A o (rep ρ) ρ) : ℝ) ≤ δ * #A := by
    intro ρ hρ
    have hρr := hLsub hρ
    refine hfew p₂ (rep ρ) ρ₁ ρ hp₂o (hrepo ρ hρr) hρ₁ (radii_pos hρr) hring₁
      (mem_filter.1 hρ).2 ?_ ?_
    · rintro ⟨h1, h2⟩
      rw [hrepd ρ hρr] at h1
      exact hp₂ρ (h1.trans h2.symm)
    · rintro ⟨h1, h2⟩
      rw [hrepd ρ hρr] at h2
      exact hp₂ρ (h1.trans h2.symm)
  have hpair : ∀ i ∈ insert (p₂, ρ₁) (Large.image g), ∀ j ∈ insert (p₂, ρ₁) (Large.image g),
      i ≠ j → (#(lam A o i.1 i.2 ∩ lam A o j.1 j.2) : ℝ) ≤ δ * #A := by
    intro i hi j hj hij
    rcases mem_insert.1 hi with rfl | hi
    · rcases mem_insert.1 hj with rfl | hj
      · exact absurd rfl hij
      · obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 hj
        exact hmix ρ hρ
    · obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 hi
      rcases mem_insert.1 hj with rfl | hj
      · rw [inter_comm]; exact hmix ρ hρ
      · obtain ⟨ρ', hρ', rfl⟩ := mem_image.1 hj
        have hne : ρ ≠ ρ' := fun h => hij (by rw [h])
        have hρr := hLsub hρ
        have hρr' := hLsub hρ'
        refine hfew (rep ρ) (rep ρ') ρ ρ' (hrepo ρ hρr) (hrepo ρ' hρr') (radii_pos hρr)
          (radii_pos hρr') (mem_filter.1 hρ).2 (mem_filter.1 hρ').2 ?_ ?_
        · rintro ⟨-, h2⟩
          exact hne h2
        · rintro ⟨h1, -⟩
          rw [hrepd ρ hρr] at h1
          exact hne h1
  have hclaim := claim_sum_of_distinct hK (insert (p₂, ρ₁) (Large.image g))
    (fun i => lam A o i.1 i.2) (mul_nonneg hδ0 hn0.le)
    (fun i hi => lam_subset_distSet (hIA i hi) _) hpair
  rw [sum_insert hnotin, sum_image fun a _ b _ h => hginj h] at hclaim
  -- lower bounds
  have hp₂ring : p₂ ∉ ring A o ρ₁ := fun h => hp₂ρ (mem_ring.1 h).2
  have hlow1 := card_ring_le_of_notMem A hp₂o hp₂ring
  have hlow2 : ∑ ρ ∈ Large, (#(ring A o ρ) : ℝ) - #Large ≤
      2 * ∑ ρ ∈ Large, (#(lam A o (rep ρ) ρ) : ℝ) := by
    have e1 : ∑ ρ ∈ Large, ((#(ring A o ρ) : ℝ) - 1) ≤
        ∑ ρ ∈ Large, 2 * (#(lam A o (rep ρ) ρ) : ℝ) :=
      sum_le_sum fun ρ hρ => card_ring_sub_one_le A (hrepo ρ (hLsub hρ)) ρ
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at e1
    exact e1
  -- counting sites
  have hsites : (#A : ℝ) - 1 ≤ ∑ ρ ∈ radii A o, (#(ring A o ρ) : ℝ) := by
    have e1 := sum_card_ring A o
    have e2 := pred_card_le_card_erase (s := A) (a := o)
    have e3 : #A ≤ (∑ ρ ∈ radii A o, #(ring A o ρ)) + 1 := by omega
    have e4 : (#A : ℝ) ≤ ((∑ ρ ∈ radii A o, #(ring A o ρ) : ℕ) : ℝ) + 1 := by exact_mod_cast e3
    push_cast at e4
    linarith
  have hsplit := sum_filter_add_sum_filter_not (radii A o)
    (fun ρ => ε * #A ≤ #(ring A o ρ)) (fun ρ => (#(ring A o ρ) : ℝ))
  have hsmall : ∑ ρ ∈ (radii A o).filter (fun ρ => ¬ ε * #A ≤ #(ring A o ρ)),
      (#(ring A o ρ) : ℝ) ≤ M * (ε * #A) := by
    calc ∑ ρ ∈ (radii A o).filter (fun ρ => ¬ ε * #A ≤ #(ring A o ρ)), (#(ring A o ρ) : ℝ)
        ≤ ∑ _ρ ∈ (radii A o).filter (fun ρ => ¬ ε * #A ≤ #(ring A o ρ)), ε * #A :=
          sum_le_sum fun ρ hρ => (not_le.1 (mem_filter.1 hρ).2).le
      _ = #((radii A o).filter (fun ρ => ¬ ε * #A ≤ #(ring A o ρ))) * (ε * #A) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ M * (ε * #A) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hε0 hn0.le)
          exact_mod_cast (card_le_card (filter_subset _ _)).trans hrad
  have hfinal := all_on_ring_arith (n := #A) (c := c) (ε := ε) (δ := δ) (K := K) (M := M)
    (cL := #Large) hn0 hclaim (Nat.cast_nonneg _) hIcard hδ0 hδ hlow1 hring hlow2
    (by exact_mod_cast hLcard) (by rw [hsplit]; exact hsites) hsmall hε hε0
  linarith

theorem concentration_of_few_distances (K : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → 2 * #(distSet A) ≤ #A + 2 * K →
      ∀ (z : ℂ) (ρ : ℝ), c * #A ≤ #(A.filter fun p => dist p z = ρ) →
        0 < ρ ∧ ∀ q ∈ A, q ≠ z → dist q z = ρ := by
  have hc'0 : 0 < min c 1 := lt_min hc one_pos
  have hc'1 : min c 1 ≤ 1 := min_le_right _ _
  set c' := min c 1 with hc'
  set M := ⌈2 / c'⌉₊ with hM
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hMc : 2 ≤ ((M : ℝ) + 1) * c' := by
    have h1 : 2 / c' ≤ M := Nat.le_ceil _
    rw [div_le_iff₀ hc'0] at h1
    linarith
  have hε0 : 0 < c' / (4 * ((M : ℝ) + 1)) := by positivity
  have hδ0 : 0 < c' / (8 * ((M : ℝ) + 1) ^ 2) := by positivity
  set ε := c' / (4 * ((M : ℝ) + 1)) with hε
  set δ := c' / (8 * ((M : ℝ) + 1) ^ 2) with hδ
  have hεeq : ε * (4 * ((M : ℝ) + 1)) = c' := by rw [hε]; field_simp
  have hεc : ε ≤ c' := by
    rw [hε]
    exact div_le_self hc'0.le (by linarith)
  have hδeq : ((M : ℝ) + 1) ^ 2 * δ = c' / 8 := by rw [hδ]; field_simp
  obtain ⟨n₁, hn₁⟩ := card_lam_inter_le_of_distinct K hε0 hδ0
  refine ⟨max n₁ (max (4 * K + 2 * M + 6) ⌈(4 * K + 2 * M + 3 : ℝ) / c'⌉₊), ?_⟩
  intro A hA hK z ρ hcon
  have hA1 : n₁ ≤ #A := (le_max_left _ _).trans hA
  have hA2 : 4 * K + 2 * M + 6 ≤ #A := ((le_max_left _ _).trans (le_max_right _ _)).trans hA
  have hA3 : (4 * K + 2 * M + 3 : ℝ) / c' ≤ #A :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hA)
  rw [div_le_iff₀ hc'0] at hA3
  have hn0 : (0 : ℝ) < #A := by
    have : 0 < #A := by omega
    exact_mod_cast this
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hring : c' * #A ≤ #(ring A z ρ) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hn0.le).trans hcon
  have hρ : 0 < ρ := by
    have h2 : 1 < #(ring A z ρ) := by
      have : (1 : ℝ) < #(ring A z ρ) := by linarith
      exact_mod_cast this
    obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := one_lt_card.1 h2
    by_contra hρ'
    have e1 := (mem_ring.1 hq₁).2
    have e2 := (mem_ring.1 hq₂).2
    have z1 : dist q₁ z = 0 := le_antisymm (by linarith) dist_nonneg
    have z2 : dist q₂ z = 0 := le_antisymm (by linarith) dist_nonneg
    exact hne ((dist_eq_zero.1 z1).trans (dist_eq_zero.1 z2).symm)
  have hfew : FewCommon A z ε δ := fun p p' ρ ρ' h1 h2 h3 h4 h5 h6 h7 h8 =>
    hn₁ A hA1 hK z p p' ρ ρ' h1 h2 h3 h4 h5 h6 h7 h8
  have hrad : #(radii A z) ≤ M :=
    card_radii_le_of_distinct hK hfew hρ hring hεc hMc hδ0.le (by rw [hδeq]; linarith) (by omega)
  have hall := all_on_ring_of_distinct hK hfew hρ hring hrad hε0.le hεc hεeq hδ0.le hδeq.le
    (by linarith)
  exact ⟨hρ, hall⟩

end RareDistances.CircleAux
