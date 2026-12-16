/-
An exact geometric characterization of the extremizers. For even n the
subset must be the full polygon. For odd n exactly one vertex is omitted,
and the converse allows that vertex to lie on either circle.
-/
module

public import Fishburn.Exact
public import Fishburn.Label
public import Fishburn.Radius

@[expose] public section

open Finset RareDistances RareDistances.CircleAux
open scoped Classical

namespace Fishburn.Sharp

variable {P Q : Finset ℂ} {N : ℕ} {o a : ℂ}

/-- A similarity image of the staggered regular polygons of radii 1 and
radius N. The prescribed cardinality determines the number of omissions. -/
def Model (P : Finset ℂ) (N : ℕ) : Prop :=
  ∃ o a : ℂ, a ≠ 0 ∧ P ⊆ (polygon N (radius N)).image (fun z => a*z+o)

theorem necessary (b : Balanced P o) (bad : ¬ RegularSubset P)
    (low : #(distSet P) ≤ target ((#P+1)/2)) : Model P ((#P+1)/2) := by
  have big := b.size
  have two : 1 < #(radii P o) := by
    by_contra! h
    obtain ⟨r,hr,hall⟩ := one_layer b h
    unfold target at low
    exact bad (strict_single b.convex (by omega) (by omega) hr hall)
  obtain ⟨l⟩ := layers_of_two b two
  have hn : l.N = (#P+1)/2 := by
    have lo := l.lower
    have c := l.grid_lower
    have size := l.size
    unfold target at low c
    omega
  obtain ⟨g⟩ := grid_exists l.size
  rw [← hn] at low ⊢
  have hr := g.at_target (l.inside g) l.r1 (l.realized.trans low)
  exact ⟨l.o,l.a,l.anz,by rw [← hr];exact l.cover⟩

/-- Pulling back a convex combination along a similarity gives the
corresponding combination of preimages. -/
theorem strict_similarity (ha : a ≠ 0)
    (hq : Q = P.image (fun z => (z-o)/a)) (hc : StrictConvexPosition (Q : Set ℂ)) :
    StrictConvexPosition (P : Set ℂ) := by
  let f := fun z => (z-o)/a
  have inj : Function.Injective f :=
    fun _ _ e => sub_left_injective ((div_left_inj₀ ha).1 e)
  have mem : ∀ x ∈ P, f x ∈ Q := by
    intro x hx
    rw [hq]
    exact mem_image_of_mem f hx
  intro p hp hbad
  let S := (Q:Set ℂ) \ {f p}
  let K := convexHull ℝ S
  have sub : (P:Set ℂ) \ {p} ⊆ f ⁻¹' K := by
    rintro x ⟨hx,hne⟩
    exact subset_convexHull ℝ S (show f x ∈ S from ⟨mem x hx,fun he => hne (inj he)⟩)
  have cv : Convex ℝ (f ⁻¹' K) := by
    intro x hx y hy a₁ a₂ h₁ h₂ hsum
    have eq : f (a₁ • x + a₂ • y) = a₁ • f x + a₂ • f y := by
      have e : (a₁:ℂ) + a₂ = 1 := by exact_mod_cast hsum
      simp only [f,Complex.real_smul]
      field_simp
      linear_combination o * e
    change f (a₁ • x + a₂ • y) ∈ K
    rw [eq]
    exact (convex_convexHull ℝ S) hx hy h₁ h₂ hsum
  exact hc (f p) (mem p hp) (convexHull_min sub cv hbad)

theorem regular_pullback (ha : a ≠ 0) (hq : Q = P.image (fun z => (z-o)/a))
    (h : RegularSubset P) : RegularSubset Q := by
  obtain ⟨c,w,hw,m,hm,hpow⟩ := h
  refine ⟨(c-o)/a,w/a,div_ne_zero hw ha,m,hm,?_⟩
  intro z hz
  rw [hq] at hz
  obtain ⟨x,hx,rfl⟩ := mem_image.1 hz
  have eq : ((x-o)/a-(c-o)/a)/(w/a) = (x-c)/w := by field_simp;ring
  rw [eq]
  exact hpow _ hx

theorem scale_cost (ha : a ≠ 0) (hq : Q = P.image (fun z => (z-o)/a)) :
    #(distSet P) ≤ #(distSet Q) := by
  refine card_le_card_of_injOn (fun d => d / ‖a‖) ?_ (fun _ _ _ _ e =>
    (div_left_inj₀ (norm_ne_zero_iff.2 ha)).1 e)
  intro d hd
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_distSet.1 hd
  have mem : ∀ z ∈ P, (z-o)/a ∈ Q := by
    intro z hz
    rw [hq]
    exact mem_image_of_mem (fun w => (w-o)/a) hz
  refine mem_distSet.2 ⟨_,mem _ hx,_,mem _ hy,?_,?_⟩
  · exact fun e => hne (sub_left_injective ((div_left_inj₀ ha).1 e))
  · rw [dist_eq_norm,← sub_div,sub_sub_sub_cancel_right,norm_div,dist_eq_norm]

/-- Even when an outer site is missing, at least three survive. -/
theorem grid_bad (hN : 4 ≤ N) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (sub : Q ⊆ polygon N r) (high : 2*N ≤ #Q+1) : ¬ RegularSubset Q := by
  have hn : 0 < N := by omega
  have h0 : #(Q ∪ H N) ≤ N+N := by
    rw [← card_polygon hN hr hr1]
    exact card_le_card (union_subset sub (fun _ hx => outer_in hx _))
  have e := card_union_add_card_inter Q (H N)
  have cn := card_H hn
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.1 (show 2 < #(Q ∩ H N) by omega)
  obtain ⟨xp,xh⟩ := mem_inter.1 hx
  obtain ⟨yp,yh⟩ := mem_inter.1 hy
  obtain ⟨zp,zh⟩ := mem_inter.1 hz
  rintro ⟨c,w,hw,m,hm,hreg⟩
  have hd : ∀ v ∈ Q, dist v c = ‖w‖ := by
    intro v hv
    have hn' := Complex.norm_eq_one_of_pow_eq_one (hreg v hv) (by omega)
    rw [norm_div,div_eq_iff (norm_ne_zero_iff.2 hw),one_mul] at hn'
    rwa [dist_eq_norm]
  have unit : ∀ v ∈ H N, dist v 0 = 1 := fun _ hv =>
    (dist_zero_right _).trans (H_unit hn hv)
  have cent : c = 0 := by
    by_contra ne
    rcases eq_or_eq_or_eq_of_dist_eq ne ((hd _ xp).trans (hd _ yp).symm)
      ((hd _ xp).trans (hd _ zp).symm) ((unit _ xh).trans (unit _ yh).symm)
      ((unit _ xh).trans (unit _ zh).symm) with h|h|h
    · exact xy h
    · exact xz h
    · exact yz h
  have hu : ∀ v ∈ Q, ‖v‖ = 1 := by
    intro v hv
    have eq := (hd v hv).trans (hd x xp).symm
    rwa [cent,dist_zero_right,dist_zero_right,H_unit hn xh] at eq
  have inside : Q ⊆ H N := by
    intro v hv
    rcases mem_union.1 (sub hv) with h|h
    · exact h
    · obtain ⟨u,hu',rfl⟩ := mem_image.1 h
      exact (hr1.ne ((norm_scaled (T_unit hn hu') hr).symm.trans (hu _ hv))).elim
  have := card_le_card inside
  omega

theorem sufficient (hn : 7 ≤ #P) (hm : Model P ((#P+1)/2)) :
    StrictConvexPosition (P : Set ℂ) ∧ ¬ RegularSubset P ∧
      #(distSet P) ≤ target ((#P+1)/2) := by
  let N := (#P+1)/2
  have hN : 4 ≤ N := by dsimp [N];omega
  obtain ⟨g⟩ := grid_exists hN
  obtain ⟨hr,hr1,he⟩ := g.radius_spec
  obtain ⟨o,a,ha,sub⟩ := hm
  let Q := P.image (fun z => (z-o)/a)
  have ci : #Q = #P := card_image_of_injective _
    (fun _ _ e => sub_left_injective ((div_left_inj₀ ha).1 e))
  have qs : Q ⊆ polygon N (radius N) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.1 hz
    obtain ⟨u,hu,rfl⟩ := mem_image.1 (sub hx)
    rwa [add_sub_cancel_right,mul_div_cancel_left₀ _ ha]
  have eq : Q = P.image (fun z => (z-o)/a) := rfl
  have pos : 0 < radius N := by linarith [g.half_lt]
  refine ⟨strict_similarity ha eq (g.polygon_strict hr hr1 qs),?_,?_⟩
  · intro bad
    exact grid_bad hN pos hr1 qs (by dsimp [N];omega) (regular_pullback ha eq bad)
  · exact (scale_cost ha eq).trans ((spectral_upper g.pos qs).trans he.le)

/-- Explicit roots-of-unity form of the staggered polygon model. -/
theorem model_explicit (hn : 4 ≤ N) : Model P N ↔
    ∃ o a : ℂ, a ≠ 0 ∧ ∀ p ∈ P, ((p-o)/a)^N = 1 ∨
      (((p-o)/a)/(radius N:ℂ))^N = -1 := by
  obtain ⟨g⟩ := grid_exists hn
  have rn : (radius N:ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < radius N by linarith [g.half_lt,g.radius_spec.1]).ne'
  constructor
  · rintro ⟨o,a,ha,sub⟩
    refine ⟨o,a,ha,?_⟩
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.1 (sub hp)
    rw [add_sub_cancel_right,mul_div_cancel_left₀ _ ha]
    rcases mem_union.1 hz with hz|hz
    · exact Or.inl ((mem_H g.pos).1 hz)
    · obtain ⟨y,hy,rfl⟩ := mem_image.1 hz
      right
      rw [mul_div_cancel_left₀ _ rn]
      exact (mem_T g.pos).1 hy
  · rintro ⟨o,a,ha,h⟩
    refine ⟨o,a,ha,?_⟩
    intro p hp
    refine mem_image.2 ⟨(p-o)/a,?_,by rw [mul_div_cancel₀ _ ha,sub_add_cancel]⟩
    rcases h p hp with he|he
    · exact outer_in ((mem_H g.pos).2 he) _
    · have mem := inner_in ((mem_T g.pos).2 he) (radius N)
      rwa [mul_div_cancel₀ _ rn] at mem

theorem classification : ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ #P →
    ((StrictConvexPosition (P : Set ℂ) ∧ ¬ RegularSubset P ∧
      #(distSet P) = target ((#P+1)/2)) ↔ Model P ((#P+1)/2)) := by
  obtain ⟨m,hm⟩ := balance
  obtain ⟨l,hl⟩ := below_target
  refine ⟨max 12 (max m l),?_⟩
  intro P hn
  have big : 12 ≤ #P := (le_max_left _ _).trans hn
  have mn : m ≤ #P := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have ln : l ≤ #P := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  constructor
  · rintro ⟨hc,hnr,hD⟩
    obtain ⟨o,b⟩ := hm P mn hc (by rw [hD];unfold target;omega)
    exact necessary b hnr hD.le
  · intro mod
    obtain ⟨hc,bad,hD⟩ := sufficient (by omega) mod
    exact ⟨hc,bad,le_antisymm hD (not_lt.1 fun lt => bad (hl P ln hc lt))⟩

end Fishburn.Sharp

namespace Fishburn
open Sharp

/-- The equivalence includes both extremality and all deletions.
There are exactly M distinct roots in either layer. Since a is nonzero
and 0 < r < 1, 2M-n ∈ {0,1} tells exactly how many sites are missing. -/
theorem verified_classification :
    ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ #P →
      let M := (#P+1)/2
      let θ := Real.pi / (M:ℝ)
      let r := if Even M then (Real.cos θ + Real.sqrt ((Real.cos θ)^2+3))/3
        else 2*Real.cos (θ/2)-1
      ((∀ p ∈ (P : Set ℂ), p ∉ convexHull ℝ ((P : Set ℂ) \ {p})) ∧
        (¬ ∃ o a : ℂ, a ≠ 0 ∧ ∃ m : ℕ, 3 ≤ m ∧ ∀ p ∈ P, ((p-o)/a)^m = 1) ∧
        #(P.offDiag.image (fun q => dist q.1 q.2)) = (3*M)/2-1) ↔
      ∃ o a : ℂ, a ≠ 0 ∧ ∀ p ∈ P, ((p-o)/a)^M = 1 ∨
        (((p-o)/a)/(r:ℂ))^M = -1 := by
  obtain ⟨m,hm⟩ := classification
  refine ⟨max 7 m,?_⟩
  intro P hn
  have big : 7 ≤ #P := (le_max_left _ _).trans hn
  exact (hm P ((le_max_right _ _).trans hn)).trans (model_explicit (by omega))

end Fishburn

#print axioms Fishburn.verified_classification
