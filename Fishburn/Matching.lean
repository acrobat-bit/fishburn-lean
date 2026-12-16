/-
Turning repeated block shapes into a family of direct isometries.
The matching count below uses the first point of each disjoint column block.
-/
module

public import Fishburn.Table
public import RareDistances.RichRotations

@[expose] public section

open Finset RareDistances RareDistances.AnchorsAux
open scoped Classical

namespace Fishburn

noncomputable def hits (A : Finset ℂ) (g : ℂ × ℂ) : Finset ℂ :=
  A.filter (fun z => ∃ w ∈ A, g.1 * w + g.2 = z)

/-- Try the similarity taking both marked points to their counterparts.
If its scale differs from one, take the translation matching the first points.
This harmless completion gives an isometry even for rows with no matching blocks. -/
noncomputable def motion (u : ℕ → Fin 3 → ℂ) (p : ℕ × ℕ) : ℂ × ℂ :=
  let g := iso (u p.1 0) (u p.1 1) (u p.2 0) (u p.2 1)
  if ‖g.1‖ = 1 then g else (1,u p.2 0-u p.1 0)

theorem motion_norm (u : ℕ → Fin 3 → ℂ) (p : ℕ × ℕ) :
    ‖(motion u p).1‖ = 1 := by
  unfold motion
  dsimp only
  split
  · assumption
  · exact norm_one

theorem motion_first (u : ℕ → Fin 3 → ℂ) (p : ℕ × ℕ) :
    (motion u p).1 * u p.1 0 + (motion u p).2 = u p.2 0 := by
  unfold motion
  dsimp only
  split
  · exact iso_apply_fst _ _ _ _
  · simp

theorem motion_maps {u : ℕ → Fin 3 → ℂ} {v : ℕ → Fin 5 → ℂ}
    {i i' j j' : ℕ} {Z : Shape} (hneq : u i 0 ≠ u i 1)
    (h₁ : Represents Z (u i) (v j)) (h₂ : Represents Z (u i') (v j')) :
    (motion u (i,i')).1 * v j 0 + (motion u (i,i')).2 = v j' 0 := by
  obtain ⟨a,b,ha,hu,hv⟩ := h₁
  obtain ⟨a',b',ha',hu',hv'⟩ := h₂
  have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (ha.trans_ne one_ne_zero)
  let α := a'/a
  let β := b'-α*b
  have hnorm : ‖α‖ = 1 := by dsimp [α]; rw [norm_div, ha, ha', div_one]
  have hmap : ∀ z : ℂ, α*(a*z+b)+β = a'*z+b' := by
    intro z
    dsimp [β,α]
    field_simp
    ring
  have hrow : ∀ k, α * u i k + β = u i' k := by
    intro k
    rw [hu k,hu' k,hmap]
  have eq : iso (u i 0) (u i 1) (u i' 0) (u i' 1) = (α,β) := by
    have hsub : u i 1 - u i 0 ≠ 0 := sub_ne_zero.2 hneq.symm
    have e : (u i' 1 - u i' 0) / (u i 1 - u i 0) = α := by
      apply (div_eq_iff hsub).2
      rw [← hrow 1,← hrow 0]
      ring
    unfold iso
    rw [e]
    exact Prod.ext rfl (show u i' 0 - α * u i 0 = β by rw [← hrow 0]; ring)
  have hmotion : motion u (i,i') = (α,β) := by
    simp only [motion,eq,hnorm,ite_true]
  rw [hmotion,hv 0,hv' 0]
  exact hmap _

theorem motion_fiber {u : ℕ → Fin 3 → ℂ} {m : ℕ}
    (hu : Set.InjOn (fun i => u i 0) (Set.Iio m))
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ grid m) (g : ℂ × ℂ) :
    #(S.filter fun p => motion u p = g) ≤ m := by
  refine le_trans (card_le_card_of_injOn (t := range m) (fun p : ℕ × ℕ => p.1) ?_ ?_)
    (card_range m).le
  · intro p hp
    exact (mem_product.1 (hS (mem_filter.1 hp).1)).1
  · intro p hp q hq he
    obtain ⟨hp',hpg⟩ := mem_filter.1 hp
    obtain ⟨hq',hqg⟩ := mem_filter.1 hq
    have ep := motion_first u p
    have eq := motion_first u q
    have e : p.1 = q.1 := he
    rw [hpg,e] at ep
    rw [hqg] at eq
    exact Prod.ext e (hu (mem_range.1 (mem_product.1 (hS hp')).2)
      (mem_range.1 (mem_product.1 (hS hq')).2) (ep.symm.trans eq))

/-- Each equal-shape pair with fixed rows gives a different hit on the target
column. Injectivity follows from the isometry and disjointness of the blocks. -/
theorem equal_shapes_le {A : Finset ℂ} {m : ℕ}
    {G : Finset (ℕ × ℕ)} {τ : ℕ × ℕ → Shape}
    {u : ℕ → Fin 3 → ℂ} {v : ℕ → Fin 5 → ℂ}
    (sub : G ⊆ grid m) (u01 : ∀ i < m, u i 0 ≠ u i 1)
    (vA : ∀ j < m, v j 0 ∈ A)
    (vinj : Set.InjOn (fun j => v j 0) (Set.Iio m))
    (hr : ∀ p ∈ G, Represents (τ p) (u p.1) (v p.2)) :
    #((G ×ˢ G).filter fun q => τ q.1 = τ q.2) ≤
      ∑ p ∈ grid m, #(hits A (motion u p)) := by
  let pair := fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1,q.2.1)
  let E := (G ×ˢ G).filter fun q => τ q.1 = τ q.2
  have unpack : ∀ q ∈ E,
      pair q ∈ grid m ∧ q.1.2 < m ∧ q.2.2 < m ∧
      (motion u (pair q)).1 * v q.1.2 0 + (motion u (pair q)).2 = v q.2.2 0 := by
    intro q hq
    obtain ⟨hq0,he⟩ := mem_filter.1 hq
    obtain ⟨h₁,h₂⟩ := mem_product.1 hq0
    obtain ⟨hi,hj⟩ := mem_product.1 (sub h₁)
    obtain ⟨hi',hj'⟩ := mem_product.1 (sub h₂)
    have r₂ := hr q.2 h₂
    rw [← he] at r₂
    exact ⟨mem_product.2 ⟨hi,hi'⟩,mem_range.1 hj,mem_range.1 hj',
      motion_maps (u01 _ (mem_range.1 hi)) (hr q.1 h₁) r₂⟩
  change #E ≤ _
  rw [card_eq_sum_card_fiberwise (f := pair) (t := grid m) (fun q hq => (unpack q hq).1)]
  refine sum_le_sum fun p hp => ?_
  refine card_le_card_of_injOn (fun q : (ℕ × ℕ) × (ℕ × ℕ) => v q.2.2 0) ?_ ?_
  · intro q hq
    obtain ⟨h,hp'⟩ := mem_filter.1 hq
    obtain ⟨_,hj,hj',he⟩ := unpack q h
    rw [hp'] at he
    exact mem_filter.2 ⟨vA _ hj',_,vA _ hj,he⟩
  · intro q hq r hrr e
    obtain ⟨h₁,hp₁⟩ := mem_filter.1 hq
    obtain ⟨h₂,hp₂⟩ := mem_filter.1 hrr
    obtain ⟨_,hj,hj',eq⟩ := unpack q h₁
    obtain ⟨_,hk,hk',er⟩ := unpack r h₂
    rw [hp₁] at eq
    rw [hp₂] at er
    have e' : v q.2.2 0 = v r.2.2 0 := e
    have h0 : (motion u p).1 ≠ 0 := norm_ne_zero_iff.1 ((motion_norm u p).trans_ne one_ne_zero)
    have eq₁ : v q.1.2 0 = v r.1.2 0 :=
      mul_left_cancel₀ h0 (add_right_cancel (eq.trans (e'.trans er.symm)))
    have pe : pair q = pair r := hp₁.trans hp₂.symm
    have ee := Prod.ext_iff.1 pe
    exact Prod.ext (Prod.ext ee.1 (vinj hj hk eq₁)) (Prod.ext ee.2 (vinj hj' hk' e'))

/-- Arithmetic for the shape count. -/
theorem mass_bound {G I Q m C : ℕ} (hm : 0 < m) (hc : 0 < C)
    (h1 : m^2 ≤ 2 * G) (h2 : I ≤ C*m) (h3 : G^2 ≤ I*Q) :
    (1 / (4 * (C : ℝ))) * (m : ℝ)^3 ≤ Q := by
  have h : m^2 * m^2 ≤ 4 * (C*m)*Q := by
    calc
      _ ≤ 2*G * (2*G) := Nat.mul_le_mul h1 h1
      _ = 4 * (G^2) := by ring
      _ ≤ 4 * (I*Q) := Nat.mul_le_mul_left 4 h3
      _ ≤ 4 * (C*m*Q) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right Q h2)
      _ = _ := by ring
  have h' : (m:ℝ)^2*m^2 ≤ 4*((C:ℝ)*m)*Q := by exact_mod_cast h
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hc' : (0:ℝ) < C := by exact_mod_cast hc
  rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < 4*(C:ℝ))]
  apply le_of_mul_le_mul_left _ hm'
  linarith

/-- A positive fraction of distinct motions each makes a positive fraction
of hits. Use the ambient set A for the hits, even though the counting
argument only needed points of the right blocks. -/
theorem many_motions {A : Finset ℂ} {m : ℕ} {u : ℕ → Fin 3 → ℂ}
    (hu : Set.InjOn (fun i => u i 0) (Set.Iio m))
    (hm : 0 < m) (hn : #A ≤ 200*m) {δ : ℝ} (hδ : 0 < δ)
    (hsum : δ * (m:ℝ)^3 ≤ ∑ p ∈ grid m, (#(hits A (motion u p)) : ℝ)) :
    ∃ S : Finset (ℂ × ℂ), (∀ g ∈ S, ‖g.1‖ = 1) ∧
      δ / 80000 * #A ≤ #S ∧ ∀ g ∈ S, δ / 80000 * #A ≤ #(hits A g) := by
  let f := fun p => (#(hits A (motion u p)) : ℝ)
  let R := (grid m).filter (fun p => δ/2 * m ≤ f p)
  let S := R.image (motion u)
  have hR : R ⊆ grid m := filter_subset _ _
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (#A : ℝ) ≤ 200*m := by exact_mod_cast hn
  have h1 : (#R:ℝ) ≤ m * #S := by
    have := card_le_mul_card_image (f := motion u) R m fun g _ => motion_fiber hu hR g
    exact_mod_cast this
  have h2 : ∑ p ∈ R, f p ≤ (#R:ℝ) * (200*m) := by
    calc
      _ ≤ ∑ _p ∈ R, (200*(m:ℝ)) := by
        refine sum_le_sum fun p _ => le_trans ?_ hn'
        exact Nat.cast_le.2 (card_filter_le _ _)
      _ = _ := by simp
  have h3 : ∑ p ∈ (grid m).filter (fun p => ¬ δ/2 * m ≤ f p), f p ≤
      (m:ℝ)^2 * (δ/2*m) := by
    let T := (grid m).filter (fun p => ¬ δ/2 * m ≤ f p)
    have hT : (#T:ℝ) ≤ (m:ℝ)^2 := by
      have hT' : #T ≤ #(grid m) := card_filter_le _ _
      rw [grid,card_product,card_range,← sq] at hT'
      exact_mod_cast hT'
    calc
      _ ≤ ∑ _p ∈ T, δ/2*m := sum_le_sum fun p hp => (not_le.1 (mem_filter.1 hp).2).le
      _ = (#T:ℝ) * (δ/2*m) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hT (by positivity)
  have eq := sum_filter_add_sum_filter_not (grid m) (fun p => δ/2*m ≤ f p) f
  change δ * (m:ℝ)^3 ≤ ∑ p ∈ grid m, f p at hsum
  rw [← eq] at hsum
  change δ * (m:ℝ)^3 ≤ (∑ p ∈ R, f p) + _ at hsum
  have hl : δ/400*m ≤ (#S:ℝ) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (m:ℝ)^2 by positivity)
    have h4 := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ 200*m by positivity)
    linarith
  have h5 : δ/80000 * #A ≤ δ/400*m := by
    linarith [mul_le_mul_of_nonneg_left hn' hδ.le]
  refine ⟨S,?_,h5.trans hl,?_⟩
  · intro g hg
    obtain ⟨p,_,rfl⟩ := mem_image.1 hg
    exact motion_norm _ _
  · intro g hg
    obtain ⟨p,hp,rfl⟩ := mem_image.1 hg
    refine h5.trans (le_trans ?_ (mem_filter.1 hp).2)
    linarith [mul_pos hδ hm']

theorem circle_of_table :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : Finset ℂ) (m M : ℕ) (x : ℕ → ℂ),
      StrictConvexPosition (A : Set ℂ) → IsChain M x → (∀ i < M, x i ∈ A) →
      0 < m → 10*m ≤ M → #A ≤ 200*m → #(distSet A) ≤ #A →
      ∃ (z : ℂ) (ρ : ℝ), c * #A ≤ #(A.filter fun p => dist p z = ρ) := by
  obtain ⟨C,hC,compress⟩ := compressed_table
  let δ := (1:ℝ)/(4*C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hr : 0 < δ/80000 := by positivity
  obtain ⟨c,hc,rot⟩ := rich_rotations_circle hr hr
  refine ⟨c,hc,?_⟩
  intro A m M x hA hx hxA hm hmM hn hD
  obtain ⟨G,τ,sub,many,small,rep⟩ := compress A m M x hA hx hxA hmM hn hD
  let u := leftBlock x
  let v := rightBlock x m
  have u01 : ∀ i < m, u i 0 ≠ u i 1 := by
    intro i hi he
    have h : 5*i+0 = 5*i+1 := hx.injOn
      (show 5*i+0 < M by omega) (show 5*i+1 < M by omega) he
    omega
  have uinj : Set.InjOn (fun i => u i 0) (Set.Iio m) := by
    intro i hi j hj e
    rw [Set.mem_Iio] at hi hj
    have h : 5*i+0 = 5*j+0 := hx.injOn
      (show 5*i+0 < M by omega) (show 5*j+0 < M by omega) e
    omega
  have vA : ∀ j < m, v j 0 ∈ A := fun j hj => hxA (10*m-1-(5*j+0)) (by omega)
  have vinj : Set.InjOn (fun j => v j 0) (Set.Iio m) := by
    intro i hi j hj e
    rw [Set.mem_Iio] at hi hj
    have h : 10*m-1-(5*i+0) = 10*m-1-(5*j+0) := hx.injOn
      (show 10*m-1-(5*i+0) < M by omega) (show 10*m-1-(5*j+0) < M by omega) e
    omega
  have hsum : δ * (m:ℝ)^3 ≤ ∑ p ∈ grid m, (#(hits A (motion u p)) : ℝ) := by
    have cs := sq_card_le_card_image_mul G τ
    have lb := mass_bound hm hC many small cs
    have ub := equal_shapes_le (A:=A) (u:=u) (v:=v) (τ:=τ) sub u01 vA vinj rep
    refine lb.trans ?_
    exact_mod_cast ub
  obtain ⟨S,hunit,hN,hRich⟩ := many_motions uinj hm hn hδ hsum
  exact rot A S (fun _ hv => card_pairs_le_two hA hv) hunit hN hRich

/-- Heavy circle inverse theorem. The input concerns the set of all lengths,
with no information about their multiplicities. -/
theorem large_circle :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℂ, 200 ≤ #A →
      StrictConvexPosition (A : Set ℂ) → #(distSet A) ≤ #A →
      ∃ (z : ℂ) (ρ : ℝ), c * #A ≤ #(A.filter fun p => dist p z = ρ) := by
  obtain ⟨c,hc,ht⟩ := circle_of_table
  refine ⟨c,hc,?_⟩
  intro A hn hA hD
  have houter : A ⊆ outer A 1 := by
    intro p hp
    apply mem_outer.2
    refine ⟨hp,?_⟩
    have hpv : p ∈ hullVertices A := by
      refine mem_filter.2 ⟨hp,?_⟩
      have h : (↑(A.erase p) : Set ℂ) = (A : Set ℂ) \ {p} := by ext; simp [and_comm]
      rw [h]
      exact hA p hp
    change p ∉ A \ hullVertices A
    exact fun h => (mem_sdiff.1 h).2 hpv
  obtain ⟨M,x,hx,hxA,hM⟩ := exists_chain_subset_outer A 1 A houter
  exact ht A (#A/100) M x hA hx hxA (by omega) (by omega) (by omega) hD

end Fishburn
