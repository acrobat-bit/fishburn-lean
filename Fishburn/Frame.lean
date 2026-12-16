/-
An explicit estimate for direct isometries acting on five-point frames.
The indices can describe overlapping windows of a chain. Strict convexity
prevents a nonzero translation from taking three vertices to vertices.
-/
module

public import Fishburn.Matching

@[expose] public section

open Finset RareDistances RareDistances.AnchorsAux
open scoped Classical

namespace Fishburn.Quant

/-- Each move g has linear part a g and translation b g. The starting
vertices distinguish the frames, and the affine maps distinguish the moves. -/
structure Frames (P : Finset ℂ) (m : ℕ) where
  convex : StrictConvexPosition (P : Set ℂ)
  x : ℕ → Fin 5 → ℂ
  inside : ∀ u < m, ∀ k, x u k ∈ P
  distinct : ∀ u < m, Function.Injective (x u)
  first : Set.InjOn (fun u => x u 0) (Set.Iio m)
  a : ℕ → ℂ
  b : ℕ → ℂ
  unit : ∀ g, ‖a g‖ = 1
  unique : ∀ g < m, ∀ f < m, a g = a f → b g = b f → g = f

namespace Frames

variable {P : Finset ℂ} {m : ℕ} (F : Frames P m)

def Maps (g u y : ℕ) : Prop := ∀ k, F.a g * F.x u k + F.b g = F.x y k

def dir (u : ℕ) (k : Fin 5) : ℂ := F.x u k - F.x u 0

theorem an (g : ℕ) : F.a g ≠ 0 :=
  norm_ne_zero_iff.1 ((F.unit g).trans_ne one_ne_zero)

theorem rigid {u v : ℕ} (hu : u < m) (hv : v < m)
    (h : ∀ k, F.dir u k = F.dir v k) : u = v := by
  suffices e : F.x u 0 - F.x v 0 = 0 from F.first hu hv (sub_eq_zero.1 e)
  by_contra hn
  have h₁ := card_pairs_le_two F.convex hn
  have h₂ : #(univ : Finset (Fin 5)) ≤
      #((P ×ˢ P).filter fun q => q.2 - q.1 = F.x u 0 - F.x v 0) := by
    refine card_le_card_of_injOn (fun k => (F.x v k,F.x u k)) ?_ ?_
    · intro k _
      have e := h k
      unfold dir at e
      exact mem_filter.2 ⟨mem_product.2 ⟨F.inside v hv k,F.inside u hu k⟩,
        show F.x u k - F.x v k = _ by linear_combination e⟩
    · intro k _ l _ e
      exact F.distinct v hv (congrArg Prod.fst e)
  have bad := h₂.trans h₁
  simp at bad

theorem directions {g u y : ℕ} (h : F.Maps g u y) (k : Fin 5) :
    F.a g * F.dir u k = F.dir y k := by
  unfold dir
  rw [← h k,← h 0]
  ring

theorem same_input {g u v y : ℕ} (hu : u < m) (hv : v < m)
    (h : F.Maps g u y) (e : F.Maps g v y) : u = v :=
  F.first hu hv (mul_left_cancel₀ (F.an g) (add_right_cancel ((h 0).trans (e 0).symm)))

theorem same_move {g f u w : ℕ} (hg : g < m) (hf : f < m) (hu : u < m)
    (h : F.Maps g u w) (e : F.Maps f u w) : g = f := by
  have ne : F.dir u 1 ≠ 0 :=
    sub_ne_zero.2 ((F.distinct u hu).ne (by decide))
  have ha := mul_right_cancel₀ ne ((F.directions h 1).trans (F.directions e 1).symm)
  refine F.unique g hg f hf ha ?_
  have b := (h 0).trans (e 0).symm
  rw [ha] at b
  exact add_left_cancel b

theorem different_rotations {g f u v y : ℕ} (hg : g < m) (hf : f < m)
    (hu : u < m) (hv : v < m) (ne : g ≠ f)
    (h : F.Maps g u y) (e : F.Maps f v y) : F.a g ≠ F.a f := by
  intro eq
  have uv : u = v := by
    apply F.rigid hu hv
    intro k
    apply mul_left_cancel₀ (F.an g)
    rw [F.directions h k,eq,F.directions e k]
  subst v
  exact ne (F.same_move hg hf hu h e)

/-- g(u) = f(v), h(u) = w and h(v) = z determine the vectors of z
from its first vertex, without having to know h. -/
theorem conjugate {g f h u v y w z : ℕ} (gu : F.Maps g u y) (fv : F.Maps f v y)
    (hu : F.Maps h u w) (hv : F.Maps h v z) (k : Fin 5) :
    F.a f * F.dir z k = F.a g * F.dir w k := by
  rw [← F.directions hv k,← F.directions hu k,mul_left_comm (F.a f),
    mul_left_comm (F.a g),F.directions fv k,F.directions gu k]

/-- The common center is the fixed point of the relative rotation. -/
noncomputable def center (g f : ℕ) : ℂ := (F.b f - F.b g)/(F.a g - F.a f)

theorem radius_eq {g f h u v y w z : ℕ} (ne : F.a g ≠ F.a f)
    (gu : F.Maps g u y) (fv : F.Maps f v y) (hu : F.Maps h u w)
    (hv : F.Maps h v z) :
    dist (F.x u 0) (F.center g f) = ‖F.x z 0 - F.x w 0‖ / ‖F.a g - F.a f‖ := by
  have nn := sub_ne_zero.2 ne
  have h₁ : (F.a g - F.a f) * (F.x u 0 - F.center g f) =
      F.a f * (F.x v 0 - F.x u 0) := by
    rw [center,mul_sub,mul_div_cancel₀ _ nn]
    linear_combination gu 0 - fv 0
  have h₂ : F.x z 0 - F.x w 0 = F.a h * (F.x v 0 - F.x u 0) := by
    rw [← hv 0,← hu 0]
    ring
  rw [dist_eq_norm,eq_div_iff (norm_ne_zero_iff.2 nn),mul_comm,← norm_mul,h₁,h₂,
    norm_mul,norm_mul,F.unit,F.unit]

end Frames
end Fishburn.Quant
