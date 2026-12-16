/-
Even and odd sites on a regular 2N-gon. A real part is the cosine of a
central angle. No ordering of the N angles will be needed.
-/
module

public import Fishburn.Gap
public import Fishburn.Upper

@[expose] public section

open Finset
open scoped Classical Real ComplexConjugate

namespace Fishburn.Sharp

noncomputable def H (N : ℕ) : Finset ℂ := Polynomial.nthRootsFinset N 1
noncomputable def T (N : ℕ) : Finset ℂ := Polynomial.nthRootsFinset N (-1)

variable {N : ℕ}

theorem mem_H (h : 0 < N) {z : ℂ} : z ∈ H N ↔ z^N = 1 :=
  Polynomial.mem_nthRootsFinset h 1

theorem mem_T (h : 0 < N) {z : ℂ} : z ∈ T N ↔ z^N = -1 :=
  Polynomial.mem_nthRootsFinset h (-1)

theorem card_H (h : 0 < N) : #(H N) = N :=
  (Complex.isPrimitiveRoot_exp N h.ne').card_nthRootsFinset

theorem H_one (h : 0 < N) : 1 ∈ H N := Polynomial.one_mem_nthRootsFinset h

theorem H_unit (h : 0 < N) {x : ℂ} (hx : x ∈ H N) : ‖x‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one ((mem_H h).1 hx) h.ne'

theorem T_unit (h : 0 < N) {x : ℂ} (hx : x ∈ T N) : ‖x‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one (n := N*2) _ (by omega)
  rw [pow_mul, (mem_T h).1 hx]
  norm_num

theorem H_inv (h : 0 < N) {x : ℂ} (hx : x ∈ H N) : x⁻¹ ∈ H N := by
  rw [mem_H h, inv_pow, (mem_H h).1 hx, inv_one]

theorem T_inv (h : 0 < N) {x : ℂ} (hx : x ∈ T N) : x⁻¹ ∈ T N := by
  rw [mem_T h, inv_pow, (mem_T h).1 hx, inv_neg, inv_one]

theorem H_mul_H (h : 0 < N) {x y : ℂ} (hx : x ∈ H N) (hy : y ∈ H N) :
    x*y ∈ H N := by
  rw [mem_H h, mul_pow, (mem_H h).1 hx, (mem_H h).1 hy, one_mul]

theorem T_mul_H (h : 0 < N) {x y : ℂ} (hx : x ∈ T N) (hy : y ∈ H N) :
    x*y ∈ T N := by
  rw [mem_T h, mul_pow, (mem_T h).1 hx, (mem_H h).1 hy, mul_one]

theorem T_mul_T (h : 0 < N) {x y : ℂ} (hx : x ∈ T N) (hy : y ∈ T N) :
    x*y ∈ H N := by
  rw [mem_H h,mul_pow,(mem_T h).1 hx,(mem_T h).1 hy,neg_mul_neg,one_mul]

theorem T_not_one (h : 0 < N) {x : ℂ} (hx : x ∈ T N) : x ≠ 1 := by
  intro he
  have h1 := (mem_T h).1 hx
  rw [he,one_pow] at h1
  norm_num at h1

theorem unit_ne {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 :=
  norm_ne_zero_iff.1 (hz.trans_ne one_ne_zero)

theorem unit_coordinates {z : ℂ} (hz : ‖z‖ = 1) : z.im^2 = 1-z.re^2 := by
  have he := RareDistances.AnchorsAux.norm_sq_eq z
  rw [hz, one_pow] at he
  linarith

theorem unit_re_lt {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) : z.re < 1 := by
  have he := unit_coordinates hz
  by_contra! h
  have re : z.re = 1 := by nlinarith [sq_nonneg z.im]
  have im : z.im = 0 := by nlinarith
  exact hne (Complex.ext re im)

theorem unit_re_eq {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (he : z.re = w.re) :
    z = w ∨ z = w⁻¹ := by
  have hi : z.im^2 = w.im^2 := by rw [unit_coordinates hz, unit_coordinates hw, he]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hi with e|e
  · exact Or.inl (Complex.ext he e)
  · rw [Complex.inv_eq_conj hw]
    right
    exact Complex.ext he e

theorem unit_inv_re {x : ℂ} (h : ‖x‖ = 1) : x⁻¹.re = x.re := by
  rw [Complex.inv_eq_conj h, Complex.conj_re]

theorem half_step (hn : 4 ≤ N) : ∃ v ∈ T N, (1:ℝ)/2 < v.re := by
  have h : 0 < N := by omega
  have hnR : (3:ℝ) < N := by exact_mod_cast (show 3 < N by omega)
  let θ := π / (N:ℝ)
  refine ⟨Complex.exp ((θ:ℂ) * Complex.I), ?_, ?_⟩
  · rw [mem_T h, ← Complex.exp_nat_mul]
    have arg : (N:ℂ) * ((θ:ℂ)*Complex.I) = (π:ℂ)*Complex.I := by
      dsimp [θ]
      push_cast
      have hnC : (N:ℂ) ≠ 0 := by exact_mod_cast h.ne'
      field_simp
    rw [arg, Complex.exp_pi_mul_I]
  · have lt : θ < π/3 :=
      div_lt_div_of_pos_left Real.pi_pos (by norm_num) hnR
    have pos : 0 ≤ θ := by unfold θ; positivity
    have hx := Real.cos_lt_cos_of_nonneg_of_le_pi pos (show π/3 ≤ π by linarith [Real.pi_pos]) lt
    rw [Real.cos_pi_div_three] at hx
    simpa [Complex.exp_re] using hx

theorem card_T (hn : 4 ≤ N) : #(T N) = N := by
  have h : 0 < N := by omega
  obtain ⟨t,ht,-⟩ := half_step hn
  have nz := unit_ne (T_unit h ht)
  have eq : (H N).image (fun x => t*x) = T N := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.1 hz
      exact T_mul_H h ht hx
    · intro hz
      exact mem_image.2 ⟨z/t,by rw [div_eq_mul_inv];exact T_mul_T h hz (T_inv h ht),
        by rw [mul_div_cancel₀ _ nz]⟩
  rw [← eq, card_image_of_injective _ (mul_right_injective₀ nz), card_H h]

/-- Store only a maximizing odd site, avoiding angle branches. -/
structure Grid (N : ℕ) where
  size : 4 ≤ N
  v : ℂ
  hv : v ∈ T N
  top : ∀ z ∈ T N, z.re ≤ v.re

theorem grid_exists (hn : 4 ≤ N) : Nonempty (Grid N) := by
  obtain ⟨x,hx,-⟩ := half_step hn
  obtain ⟨v,hv,ht⟩ := exists_max_image (T N) Complex.re ⟨x,hx⟩
  exact ⟨⟨hn,v,hv,ht⟩⟩

namespace Grid

variable (g : Grid N)

theorem pos (g : Grid N) : 0 < N := by have := g.size; omega

noncomputable def c := g.v.re

theorem half_lt : 1/2 < g.c := by
  obtain ⟨x,hx,h⟩ := half_step g.size
  exact h.trans_le (g.top _ hx)

theorem lt_one : g.c < 1 := unit_re_lt (T_unit g.pos g.hv) (T_not_one g.pos g.hv)

end Grid

theorem neg_one_cases (h : 0 < N) : (-1:ℂ) ∈ H N ∨ (-1:ℂ) ∈ T N := by
  rw [mem_H h, mem_T h]
  apply eq_or_eq_neg_of_sq_eq_sq
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp

theorem HT_excl (h : 0 < N) {z : ℂ} (he : z ∈ H N) (ho : z ∈ T N) : False := by
  have eq := ((mem_H h).1 he).symm.trans ((mem_T h).1 ho)
  norm_num at eq

theorem spacing_product {a b : ℂ} {k : ℝ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h1 : (a*b).re ≤ k) (h2 : (a*b⁻¹).re ≤ k) :
    (1-k^2)*(1-b.re^2) ≤ (a.re-k*b.re)^2 := by
  rw [Complex.mul_re] at h1
  rw [Complex.inv_eq_conj hb, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h2
  refine spacing (u := a.im*b.im) (by linarith) h1 ?_
  rw [mul_pow, unit_coordinates ha, unit_coordinates hb]

namespace Grid

variable (g : Grid N)

theorem even_cap {a : ℂ} (ha : a ∈ H N) (hne : a ≠ 1) : a.re ≤ 2*g.c^2-1 := by
  have h := spacing_product (T_unit g.pos g.hv) (H_unit g.pos ha)
    (g.top _ (T_mul_H g.pos g.hv ha)) (g.top _ (T_mul_H g.pos g.hv (H_inv g.pos ha)))
  change (1-g.c^2)*(1-a.re^2) ≤ (g.c-g.c*a.re)^2 at h
  by_contra! hgt
  have t := unit_re_lt (H_unit g.pos ha) hne
  linarith [mul_pos (sub_pos.2 hgt) (sub_pos.2 t)]

theorem cap {a : ℂ} (ha : a ∈ H N ∨ a ∈ T N) (hne : a ≠ 1) : a.re ≤ g.c := by
  rcases ha with he|ho
  · have := g.half_lt
    have := g.lt_one
    nlinarith [g.even_cap he hne]
  · exact g.top _ ho

theorem floor_re {a : ℂ} (ha : a ∈ H N ∨ a ∈ T N) (hne : a ≠ -1) : -g.c ≤ a.re := by
  have hneg : -a ∈ H N ∨ -a ∈ T N := by
    rw [← neg_one_mul]
    rcases neg_one_cases g.pos with h|h <;> rcases ha with e|e
    · exact Or.inl (H_mul_H g.pos h e)
    · rw [mul_comm]
      exact Or.inr (T_mul_H g.pos e h)
    · exact Or.inr (T_mul_H g.pos h e)
    · exact Or.inl (T_mul_T g.pos h e)
  have t := g.cap hneg (show -a ≠ 1 by simpa [neg_eq_iff_eq_neg] using hne)
  rw [Complex.neg_re] at t
  linarith

theorem mixed_gap {a b : ℂ} (ha : a ∈ H N) (hb : b ∈ T N)
    (hn : b ≠ -1) (hlt : b.re < a.re) :
    (1-g.c)*(1+g.c-b.re) ≤ a.re-b.re := by
  have h1 : a*b ∈ T N := mul_comm a b ▸ T_mul_H g.pos hb ha
  have h2 : a*b⁻¹ ∈ T N := mul_comm a b⁻¹ ▸ T_mul_H g.pos (T_inv g.pos hb) ha
  exact gap_between g.half_lt g.lt_one (g.floor_re (.inr hb) hn) (g.top _ hb) hlt
    (spacing_product (H_unit g.pos ha) (T_unit g.pos hb) (g.top _ h1) (g.top _ h2))

theorem mixed_gap' {a b : ℂ} (ha : a ∈ T N) (hb : b ∈ H N) (hb1 : b ≠ 1)
    (hn : b ≠ -1) (hlt : b.re < a.re) :
    (1-g.c)*(1+g.c-b.re) ≤ a.re-b.re :=
  gap_between g.half_lt g.lt_one (g.floor_re (.inl hb) hn) (g.cap (.inl hb) hb1) hlt
    (spacing_product (T_unit g.pos ha) (H_unit g.pos hb)
      (g.top _ (T_mul_H g.pos ha hb)) (g.top _ (T_mul_H g.pos ha (H_inv g.pos hb))))

theorem self_gap {a b : ℂ} (ha : a ∈ H N) (hb : b ∈ H N) (hb1 : b ≠ 1)
    (hlt : b.re < a.re) :
    (1-g.c^2)*(1-b.re) ≤ a.re-b.re := by
  by_cases hn : b = -1
  · have h : (-1:ℂ) ∈ H N := hn ▸ hb
    have ho : -a ∈ H N := by rw [← neg_one_mul]; exact H_mul_H g.pos h ha
    have hn1 : -a ≠ 1 := by
      intro hbad
      have e : a = b := (neg_eq_iff_eq_neg.1 hbad).trans hn.symm
      exact hlt.ne (congrArg Complex.re e.symm)
    have lo := g.even_cap ho hn1
    rw [Complex.neg_re] at lo
    rw [hn,Complex.neg_re,Complex.one_re] at hlt ⊢
    linarith
  have nz := unit_ne (H_unit g.pos hb)
  have e : a*b ≠ 1 := by
    intro h
    have e1 : a = b⁻¹ := by rw [← one_div, eq_div_iff nz]; exact h
    rw [e1,unit_inv_re (H_unit g.pos hb)] at hlt
    exact lt_irrefl _ hlt
  have e' : a*b⁻¹ ≠ 1 := by
    rw [Ne, ← div_eq_mul_inv, div_eq_one_iff_eq nz]
    exact fun e => hlt.ne (congrArg Complex.re e.symm)
  exact gap_within g.half_lt g.lt_one (g.floor_re (.inl hb) hn) (g.even_cap hb hb1) hlt
    (spacing_product (H_unit g.pos ha) (H_unit g.pos hb)
      (g.even_cap (H_mul_H g.pos ha hb) e)
      (g.even_cap (H_mul_H g.pos ha (H_inv g.pos hb)) e'))

end Grid
end Fishburn.Sharp
