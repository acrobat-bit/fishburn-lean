/-
A quotient of infinite order can be detected by a rational-valued
additive label. Use a rational linear functional on the complex plane
annihilating 2πi, composed with the logarithm. An extremal-fiber argument
then gives 3⌈n/2⌉ distinct quotients, including in the odd case.
-/
module

public import Fishburn.Orbit
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

open Finset RareDistances
open scoped Classical Real

namespace Fishburn.Sharp

theorem label_of_infinite {d : ℂ} (hd : d ≠ 0)
    (hi : ∀ m : ℕ, 0 < m → d^m ≠ 1) :
    ∃ f : ℂ → ℚ, f d ≠ 0 ∧ ∀ x y : ℂ, x ≠ 0 → y ≠ 0 → f (x/y) = f x - f y := by
  let τ : ℂ := 2 * π * Complex.I
  have hlog : Complex.log d ∉ Submodule.span ℚ ({τ} : Set ℂ) := by
    intro h
    obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.1 h
    apply hi q.den q.den_pos
    have e : (q.den:ℂ) * Complex.log d = (q.num:ℂ)*τ := by
      rw [← hq,Rat.smul_def,Rat.cast_def]
      have hn : (q.den:ℂ) ≠ 0 := by exact_mod_cast q.den_ne_zero
      field_simp
    have ex := (Complex.exp_eq_one_iff (x := (q.den:ℂ)*Complex.log d)).2 ⟨q.num,e⟩
    rwa [Complex.exp_nat_mul,Complex.exp_log hd] at ex
  obtain ⟨φ,hφ,hker⟩ := Submodule.exists_le_ker_of_notMem hlog
  have hτ : φ τ = 0 := LinearMap.mem_ker.1 (hker (Submodule.subset_span (by simp)))
  refine ⟨fun z => φ (Complex.log z),hφ,?_⟩
  intro x y hx hy
  have exp : Complex.exp (Complex.log (x/y)) = Complex.exp (Complex.log x - Complex.log y) := by
    rw [Complex.exp_log (div_ne_zero hx hy),Complex.exp_sub,Complex.exp_log hx,Complex.exp_log hy]
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 exp
  change Complex.log (x/y) = Complex.log x - Complex.log y + (m:ℂ)*τ at hm
  rw [← zsmul_eq_mul] at hm
  change φ (Complex.log (x/y)) = φ (Complex.log x) - φ (Complex.log y)
  rw [hm,map_add,map_zsmul,hτ,smul_zero,add_zero,map_sub]

theorem inv_injective_left {B : Finset ℂ} (nz : ∀ x ∈ B, x ≠ 0)
    {p : ℂ} (hp : p ∈ B) {X : Finset ℂ} (sub : X ⊆ B) :
    Set.InjOn (fun x => p/x) (X : Set ℂ) := by
  intro x hx y hy he
  have eq := (div_eq_div_iff (nz x (sub hx)) (nz y (sub hy))).1 he
  exact (mul_left_cancel₀ (nz p hp) eq).symm

theorem label_count {B : Finset ℂ} (hn : 7 ≤ #B) (nz : ∀ x ∈ B, x ≠ 0)
    {f : ℂ → ℚ} (form : ∀ x y : ℂ, x ≠ 0 → y ≠ 0 → f (x/y) = f x - f y)
    {u v : ℂ} (hu : u ∈ B) (hv : v ∈ B) (diff : f u ≠ f v) :
    3 * ((#B+1)/2) ≤ #(ratios B) := by
  obtain ⟨a,ha,lo⟩ := exists_min_image B f ⟨u,hu⟩
  obtain ⟨b,hb,hi⟩ := exists_max_image B f ⟨v,hv⟩
  have lt : f a < f b := by
    by_contra! h
    exact diff (by linarith [lo u hu, lo v hv, hi u hu, hi v hv])
  let L := B.filter (fun x => f x = f a)
  let R := B.filter (fun x => f x = f b)
  let P := (ratios B).filter (fun x => 0 < f x)
  let Z := (ratios B).filter (fun x => f x = 0)
  let Q := (ratios B).filter (fun x => f x < 0)
  have rl : ∀ x ∈ B, ∀ y ∈ B, f y < f x → x/y ∈ P := by
    intro x hx y hy h
    exact mem_filter.2 ⟨mem_ratios.2 ⟨x,hx,y,hy,rfl⟩,
      by rw [form _ _ (nz _ hx) (nz _ hy)]; linarith⟩
  have reverse : #P ≤ #Q := by
    refine card_le_card_of_injOn (fun x : ℂ => x⁻¹) ?_ inv_injective.injOn
    intro d hd
    obtain ⟨hr,hpos⟩ := mem_filter.1 hd
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_ratios.1 hr
    change (x/y)⁻¹ ∈ Q
    rw [inv_div]
    refine mem_filter.2 ⟨mem_ratios.2 ⟨y,hy,x,hx,rfl⟩,?_⟩
    rw [form _ _ (nz _ hx) (nz _ hy)] at hpos
    rw [form _ _ (nz _ hy) (nz _ hx)]
    linarith
  have dis : Disjoint P Q := by
    refine disjoint_left.2 ?_
    intro d dp dq
    exact (mem_filter.1 dp).2.not_gt (mem_filter.1 dq).2
  have dis' : Disjoint (P ∪ Q) Z := by
    refine disjoint_left.2 ?_
    intro d hd hz
    have e := (mem_filter.1 hz).2
    rcases mem_union.1 hd with hp|hq
    · exact (mem_filter.1 hp).2.ne e.symm
    · exact (mem_filter.1 hq).2.ne e
  have sum : #(P ∪ Q ∪ Z) ≤ #(ratios B) := card_le_card
    (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _))
  rw [card_union_of_disjoint dis', card_union_of_disjoint dis] at sum
  have zer : ∀ p ∈ B, #(B.filter (fun x => f x = f p)) ≤ #Z := by
    intro p hp
    refine card_le_card_of_injOn (fun x => x/p) ?_ (fun _ _ _ _ h => (div_left_inj₀ (nz p hp)).1 h)
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_ratios.2 ⟨x,hx,p,hp,rfl⟩,
      by rw [form _ _ (nz _ hx) (nz _ hp),h,sub_self]⟩
  have zL : #L ≤ #Z := zer a ha
  have zR : #R ≤ #Z := zer b hb
  have pL : #(B \ L) ≤ #P := by
    refine card_le_card_of_injOn (fun x => x/a) ?_ (fun _ _ _ _ h => (div_left_inj₀ (nz a ha)).1 h)
    intro x hx
    obtain ⟨hx,h⟩ := mem_sdiff.1 hx
    exact rl x hx a ha (lt_of_le_of_ne (lo x hx) (fun e => h (mem_filter.2 ⟨hx,e.symm⟩)))
  have pR : #(B \ R) ≤ #P := by
    refine card_le_card_of_injOn _ ?_ (inv_injective_left nz hb (sdiff_subset : B \ R ⊆ B))
    intro x hx
    obtain ⟨hx,h⟩ := mem_sdiff.1 hx
    exact rl b hb x hx (lt_of_le_of_ne (hi x hx) (fun e => h (mem_filter.2 ⟨hx,e⟩)))
  have lsub : L ⊆ B := filter_subset _ _
  have rsub : R ⊆ B := filter_subset _ _
  rw [card_sdiff_of_subset lsub] at pL
  rw [card_sdiff_of_subset rsub] at pR
  have ds : Disjoint L R := by
    refine disjoint_left.2 ?_
    intro x hx hy
    exact lt.ne ((mem_filter.1 hx).2.symm.trans (mem_filter.1 hy).2)
  have ss : L ∪ R ⊆ B := union_subset lsub rsub
  have cs := card_le_card ss
  rw [card_union_of_disjoint ds] at cs
  by_contra! bad
  have more : 0 < #(B \ (L ∪ R)) := by
    rw [card_sdiff_of_subset ss,card_union_of_disjoint ds]
    omega
  obtain ⟨c,hc⟩ := card_pos.1 more
  obtain ⟨hc,hne⟩ := mem_sdiff.1 hc
  have ltc : f a < f c := lt_of_le_of_ne (lo c hc) (fun e =>
    hne (mem_union_left _ (mem_filter.2 ⟨hc,e.symm⟩)))
  have ctb : f c < f b := lt_of_le_of_ne (hi c hc) (fun e =>
    hne (mem_union_right _ (mem_filter.2 ⟨hc,e⟩)))
  let J := L.image (fun x => c/x)
  let K := L.image (fun x => b/x)
  have cj : #J = #L := card_image_iff.2 (inv_injective_left nz hc lsub)
  have ck : #K = #L := card_image_iff.2 (inv_injective_left nz hb lsub)
  have sub : ∀ p ∈ B, f a < f p → L.image (fun x => p/x) ⊆ P := by
    intro p hp hp' d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.1 hd
    exact rl p hp x (lsub hx) (by rwa [(mem_filter.1 hx).2])
  have jk : Disjoint J K := by
    refine disjoint_left.2 ?_
    intro d hd hd'
    obtain ⟨x,hx,ex⟩ := mem_image.1 hd
    obtain ⟨y,hy,ey⟩ := mem_image.1 hd'
    have e := congrArg f (ex.trans ey.symm)
    rw [form _ _ (nz _ hc) (nz _ (lsub hx)), form _ _ (nz _ hb) (nz _ (lsub hy)),
      (mem_filter.1 hx).2,(mem_filter.1 hy).2] at e
    linarith
  have big : #(J ∪ K) ≤ #P := card_le_card (union_subset (sub c hc ltc) (sub b hb lt))
  rw [card_union_of_disjoint jk,cj,ck] at big
  omega

/-! A finite set of roots of unity has a common exponent. -/

theorem common_order {B : Finset ℂ} (hn : 7 ≤ #B) (nz : ∀ x ∈ B, x ≠ 0)
    (few : #(ratios B) < 3 * ((#B+1)/2)) :
    ∃ m : ℕ, 3 ≤ m ∧ ∀ d ∈ ratios B, d^m = 1 := by
  have finite : ∀ d ∈ ratios B, ∃ k : ℕ, 0 < k ∧ d^k = 1 := by
    intro d hd
    by_contra! hi
    obtain ⟨f,hf,form⟩ := label_of_infinite (ratio_ne_zero nz hd) hi
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_ratios.1 hd
    rw [form _ _ (nz _ hu) (nz _ hv)] at hf
    exact few.not_ge (label_count hn nz form hu hv (sub_ne_zero.1 hf))
  choose! k hk hpow using finite
  let M := ∏ d ∈ ratios B, k d
  have pos : 0 < M := prod_pos hk
  refine ⟨M*3, by omega, ?_⟩
  intro d hd
  have div : k d ∣ M := dvd_prod_of_mem k hd
  obtain ⟨w,hw⟩ := div
  rw [hw,mul_assoc,pow_mul,hpow d hd,one_pow]

/-- The one-circle obstruction is strictly larger than the least count
for the two-circle construction, even when n is odd. -/
theorem strict_single {P : Finset ℂ} {o : ℂ} {r : ℝ}
    (hc : StrictConvexPosition (P : Set ℂ)) (hn : 12 ≤ #P)
    (hD : 2 * #(distSet P) + 1 < 3 * ((#P+1)/2)) (hr : 0 < r)
    (hall : ∀ p ∈ P, p ≠ o → dist p o = r) :
    RegularSubset P := by
  let B := (P.erase o).image (fun p => p - o)
  have cB : #B = #(P.erase o) := card_image_of_injective _ (fun _ _ h => sub_left_injective h)
  have ha := pred_card_le_card_erase (s := P) (a := o)
  have hb : ∀ x ∈ B, x + o ∈ P := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.1 hx
    rw [sub_add_cancel]
    exact (mem_erase.1 hp).2
  have norm : ∀ x ∈ B, ‖x‖ = r := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.1 hx
    rw [← dist_eq_norm]
    exact hall p (mem_erase.1 hp).2 (mem_erase.1 hp).1
  have nz : ∀ x ∈ B, x ≠ 0 := fun x hx =>
    norm_ne_zero_iff.1 ((norm x hx).trans_ne hr.ne')
  have bound := ratio_count hr hb norm
  have ho := no_center hc hr hb norm (by omega)
  have full : #B = #P := by rw [cB,erase_eq_of_notMem ho]
  obtain ⟨m,hm,hpow⟩ := common_order (by omega) nz (by omega)
  obtain ⟨a,ha'⟩ := card_pos.1 (show 0 < #B by omega)
  refine ⟨o,a,nz _ ha',m,hm,?_⟩
  intro p hp
  have hpo : p ≠ o := by rintro rfl; exact ho hp
  exact hpow _ (mem_ratios.2 ⟨p-o,mem_image_of_mem (fun x => x-o)
    (mem_erase.2 ⟨hpo,hp⟩),a,ha',rfl⟩)

end Fishburn.Sharp

#print axioms Fishburn.Sharp.strict_single
