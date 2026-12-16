/-
Normalize one site on the outer circle to 1. Every normalized inner
direction has the same Nth power. From the outer site, two inner sites
give the same length. Their directions are mutual inverses, so the
common power is 1 or -1.
-/
module

public import Fishburn.Order
public import Fishburn.Chords

@[expose] public section

open Finset RareDistances RareDistances.CircleAux
open scoped Classical

namespace Fishburn.Sharp

structure Layers (P : Finset ℂ) where
  o : ℂ
  bal : Balanced P o
  R : ℝ
  S : ℝ
  out : R ∈ radii P o
  inn : S ∈ radii P o
  lt : S < R
  N : ℕ
  size : 4 ≤ N
  lower : (#P+1)/2 ≤ N
  upper : 1000*N ≤ 530 * #P
  out_rot : ratios (sites P o R) = H N
  in_rot : ratios (sites P o S) = H N
  a : ℂ
  origin : a ∈ sites P o R

variable {P : Finset ℂ}

theorem layers_of_two {o : ℂ} (b : Balanced P o) (h : 1 < #(radii P o)) :
    Nonempty (Layers P) := by
  suffices e : ∃ R ∈ radii P o, ∃ S ∈ radii P o, S < R by
    obtain ⟨R,hr,S,hs,lt⟩ := e
    obtain ⟨N,hn,low,high,rot₁,rot₂⟩ := b.order_exists hr hs lt.ne'
    obtain ⟨a,ha⟩ := sites_ne hr
    exact ⟨⟨o,b,R,S,hr,hs,lt,N,hn,low,high,rot₁,rot₂,a,ha⟩⟩
  obtain ⟨r,hr,s,hs,hne⟩ := one_lt_card.1 h
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨s,hs,r,hr,h⟩
  · exact ⟨r,hr,s,hs,h⟩

theorem scaled_pair (o a x y : ℂ) :
    dist (a*x+o) (a*y+o) = ‖a‖ * dist x y := by
  rw [dist_add_right,dist_eq_norm, ← mul_sub,norm_mul,dist_eq_norm]

namespace Layers

variable (l : Layers P) {x y : ℂ}

theorem pos : 0 < l.N := by have := l.size; omega
theorem r_out : 0 < l.R := radii_pos l.out
theorem r_in : 0 < l.S := radii_pos l.inn
theorem norm_a : ‖l.a‖ = l.R := sites_norm l.origin
theorem anz : l.a ≠ 0 := sites_nz l.r_out l.origin

noncomputable def r := l.S / l.R
theorem rp : 0 < l.r := div_pos l.r_in l.r_out
theorem r1 : l.r < 1 := (div_lt_one l.r_out).2 l.lt
theorem rn : (l.r:ℂ) ≠ 0 := by exact_mod_cast l.rp.ne'

noncomputable def b := l.a * (l.r:ℂ)
theorem bnz : l.b ≠ 0 := mul_ne_zero l.anz l.rn
theorem norm_b : ‖l.b‖ = l.S := by
  rw [b,norm_mul,l.norm_a,Complex.norm_real,Real.norm_eq_abs,abs_of_pos l.rp,
    r,mul_div_cancel₀ _ l.r_out.ne']

noncomputable def X := (sites P l.o l.R).image (fun x => x/l.a)
noncomputable def Y := (sites P l.o l.S).image (fun y => y/l.b)

theorem Xcard : #l.X = #(sites P l.o l.R) :=
  card_image_of_injective _ (fun _ _ h => (div_left_inj₀ l.anz).1 h)
theorem Ycard : #l.Y = #(sites P l.o l.S) :=
  card_image_of_injective _ (fun _ _ h => (div_left_inj₀ l.bnz).1 h)
theorem total : #l.X + #l.Y = #P := by
  rw [l.Xcard,l.Ycard,l.bal.total l.out l.inn l.lt.ne']
theorem denseX : 499 * #P ≤ 1000 * #l.X := by
  rw [l.Xcard,sites_card];exact l.bal.mass _ l.out
theorem denseY : 499 * #P ≤ 1000 * #l.Y := by
  rw [l.Ycard,sites_card];exact l.bal.mass _ l.inn

theorem Xmem : x ∈ l.X ↔ l.a*x ∈ sites P l.o l.R := by
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.1 hx
    rwa [mul_div_cancel₀ _ l.anz]
  · intro hx
    exact mem_image.2 ⟨l.a*x,hx,mul_div_cancel_left₀ _ l.anz⟩

theorem Ymem : y ∈ l.Y ↔ l.b*y ∈ sites P l.o l.S := by
  constructor
  · intro hy
    obtain ⟨z,hz,rfl⟩ := mem_image.1 hy
    rwa [mul_div_cancel₀ _ l.bnz]
  · intro hy
    exact mem_image.2 ⟨l.b*y,hy,mul_div_cancel_left₀ _ l.bnz⟩

theorem Xsub : l.X ⊆ H l.N := by
  intro w hw
  obtain ⟨z,hz,rfl⟩ := mem_image.1 hw
  rw [← l.out_rot]
  exact mem_ratios.2 ⟨z,hz,l.a,l.origin,rfl⟩

theorem Yunit (hy : y ∈ l.Y) : ‖y‖ = 1 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.1 hy
  rw [norm_div,sites_norm hz,l.norm_b,div_self l.r_in.ne']

theorem Ypower (hx : x ∈ l.Y) (hy : y ∈ l.Y) : x^l.N = y^l.N := by
  have h : x/y ∈ H l.N := by
    rw [← l.in_rot]
    exact mem_ratios.2 ⟨_,l.Ymem.1 hx,_,l.Ymem.1 hy, mul_div_mul_left _ _ l.bnz⟩
  have he := (mem_H l.pos).1 h
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (unit_ne (l.Yunit hy)))] at he
  exact he

theorem plength (hy : y ∈ l.Y) :
    dist (l.a+l.o) (l.b*y+l.o) ∈ lam P l.o (l.a+l.o) l.S := by
  refine mem_lam.2 ⟨_,mem_sites.1 (l.Ymem.1 hy),?_,rfl⟩
  intro he
  have e : l.b*y = l.a := add_right_cancel he
  exact l.lt.ne ((sites_norm (l.Ymem.1 hy)).symm.trans ((congrArg norm e).trans l.norm_a))

theorem cross_eq (hy : y ∈ l.Y) :
    dist (l.a+l.o) (l.b*y+l.o)^2 = l.R^2 * cross l.r y.re := by
  have eq := scaled_pair l.o l.a ((l.r:ℂ)*y) 1
  rw [← mul_assoc,mul_one,l.norm_a] at eq
  rw [dist_comm, b, eq,mul_pow,cross_sq (l.Yunit hy) (by simp : ‖(1:ℂ)‖ = 1),inv_one,mul_one]

theorem inverse_pair (l : Layers P) : ∃ y ∈ l.Y, y⁻¹ ∈ l.Y := by
  have hpin := (l.bal.pin_budget l.out l.inn l.lt.ne'
    (mem_sites.1 l.origin) (mem_sites.1 l.origin)).2
  rw [union_idempotent] at hpin
  have bound : #(lam P l.o (l.a+l.o) l.S) < #l.Y := by
    have := l.denseY
    have := l.bal.size
    omega
  obtain ⟨y,hy,z,hz,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to bound
    (f := fun w => dist (l.a+l.o) (l.b*w+l.o)) (fun _ hw => l.plength hw)
  have eq := congrArg (fun d : ℝ => d^2) e
  change dist (l.a+l.o) (l.b*y+l.o)^2 = dist (l.a+l.o) (l.b*z+l.o)^2 at eq
  rw [l.cross_eq hy,l.cross_eq hz] at eq
  have e' := mul_left_cancel₀ (pow_ne_zero _ l.r_out.ne') eq
  have h : y.re = z.re := mul_left_cancel₀ (mul_ne_zero (by norm_num) l.rp.ne')
    (sub_right_injective e')
  rcases unit_re_eq (l.Yunit hy) (l.Yunit hz) h with he|he
  · exact (ne he).elim
  · exact ⟨z,hz,he ▸ hy⟩

theorem alternative (l : Layers P) : l.Y ⊆ H l.N ∨ l.Y ⊆ T l.N := by
  obtain ⟨y,hy,hi⟩ := l.inverse_pair
  have h := l.Ypower hy hi
  rw [inv_pow] at h
  have sqy : (y^l.N)^2 = (1:ℂ)^2 := by
    calc
      _ = y^l.N * (y^l.N)⁻¹ := by rw [sq,← h]
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ (unit_ne (l.Yunit hy))),one_pow]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ sqy with e|e
  · exact Or.inl fun _ hz => (mem_H l.pos).2 ((l.Ypower hz hy).trans e)
  · exact Or.inr fun _ hz => (mem_T l.pos).2 ((l.Ypower hz hy).trans e)

end Layers
end Fishburn.Sharp
