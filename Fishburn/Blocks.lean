/-
Use the normalized K_{3,5} realizations of a marked distance table
from RareDistances.K35Classes. There are at most 42 per assignment.
-/
module

public import Fishburn.Windows

@[expose] public section

open Finset RareDistances RareDistances.AnchorsAux RareDistances.K35Classes
open scoped Classical

namespace Fishburn.Quant

structure Blocks (P : Finset ℂ) (m : ℕ) where
  convex : StrictConvexPosition (P : Set ℂ)
  u : ℕ → Fin 3 → ℂ
  v : ℕ → Fin 5 → ℂ
  mem : ∀ j < m, ∀ k, v j k ∈ P
  left : ∀ i < m, Function.Injective (u i)
  right : ∀ j < m, Function.Injective (v j)
  linj : Set.InjOn (fun i => u i 0) (Set.Iio m)
  rinj : Set.InjOn (fun j => v j 0) (Set.Iio m)

def classBound : ℕ := 10 * (Nat.choose 73 5)^3 * 42

namespace Blocks

variable {P : Finset ℂ} {m : ℕ} (B : Blocks P m)

noncomputable def lengths (q : ℕ × ℕ) : Lengths :=
  fun t => dist (B.u q.1 t.1) (B.v q.2 t.2)

theorem shapes (G : Finset (ℕ × ℕ)) (hG : G ⊆ grid m)
    (h : #(G.image B.lengths) ≤ 10*m * (Nat.choose 73 5)^3) :
    ∃ τ : ℕ × ℕ → Shape, #(G.image τ) ≤ classBound*m ∧
      ∀ p ∈ G, Represents (τ p) (B.u p.1) (B.v p.2) := by
  let S := fun l => (ncard_normSet l).1.toFinset
  let V := (G.image B.lengths).biUnion S
  have vcard : #V ≤ classBound*m := by
    refine (card_biUnion_le_card_mul _ _ 42 ?_).trans ((Nat.mul_le_mul_right _ h).trans_eq ?_)
    · intro l _
      rw [← Set.ncard_eq_toFinset_card (NormSet l) (ncard_normSet l).1]
      exact (ncard_normSet l).2
    · unfold classBound
      ac_rfl
  have reps : ∀ p ∈ G, ∃ Z ∈ V, Represents Z (B.u p.1) (B.v p.2) := by
    intro p hp
    obtain ⟨hi,hj⟩ := mem_product.1 (hG hp)
    have r := B.right p.2 (mem_range.1 hj)
    have e := B.mem p.2 (mem_range.1 hj)
    have nc : ∀ a b d : Fin 5, a < b → b < d →
        cross (B.v p.2 b - B.v p.2 a) (B.v p.2 d - B.v p.2 a) ≠ 0 :=
      fun a b d hab hbd => cross_ne B.convex (e a) (e b) (e d)
        (r.ne hab.ne) (r.ne (hab.trans hbd).ne) (r.ne hbd.ne)
    obtain ⟨Z,hZ,hrep⟩ := exists_normalised (B.left p.1 (mem_range.1 hi)) nc
    exact ⟨Z,mem_biUnion.2 ⟨B.lengths p,mem_image_of_mem _ hp,
      (Set.Finite.mem_toFinset _).2 hZ⟩,hrep⟩
  choose! τ sub rep using reps
  exact ⟨τ,(card_le_card (image_subset_iff.2 sub)).trans vcard,rep⟩

end Blocks

def row (x : ℕ → ℂ) (i : ℕ) (k : Fin 3) := x (i+k.val)
def col (x : ℕ → ℂ) (r j : ℕ) (k : Fin 5) := x (10*r-1-(j+k.val))

variable {P : Finset ℂ} {x : ℕ → ℂ} {M m r : ℕ}

def windows (hc : StrictConvexPosition (P : Set ℂ)) (hx : IsChain M x)
    (hxP : ∀ i < M, x i ∈ P) (hm : m+4 ≤ 5*r) (hr : 10*r ≤ M) : Blocks P m where
  convex := hc
  u := row x
  v := col x r
  mem j hj k := hxP (10*r-1-(j+k.val)) (by omega)
  left i hi := by
    intro a b e
    have he : i+a.val = i+b.val := hx.injOn
      (show i+a.val < M by omega) (show i+b.val < M by omega) e
    exact Fin.ext (by omega)
  right j hj := by
    intro a b e
    have he : 10*r-1-(j+a.val) = 10*r-1-(j+b.val) := hx.injOn
      (show 10*r-1-(j+a.val) < M by omega)
      (show 10*r-1-(j+b.val) < M by omega) e
    exact Fin.ext (by omega)
  linj := by
    intro i hi j hj e
    rw [Set.mem_Iio] at hi hj
    have he : i+0 = j+0 := hx.injOn (show i+0 < M by omega) (show j+0 < M by omega) e
    omega
  rinj := by
    intro i hi j hj e
    rw [Set.mem_Iio] at hi hj
    have he : 10*r-1-(i+0) = 10*r-1-(j+0) := hx.injOn
      (show 10*r-1-(i+0) < M by omega) (show 10*r-1-(j+0) < M by omega) e
    omega

theorem compress (hc : StrictConvexPosition (P : Set ℂ)) (hx : IsChain M x)
    (hxP : ∀ i < M, x i ∈ P) (hm : m+4 ≤ 5*r) (hr : 10*r ≤ M)
    (hD : #(distSet P) ≤ 10*m) :
    ∃ (B : Blocks P m) (G : Finset (ℕ × ℕ)) (τ : ℕ × ℕ → Shape),
      G ⊆ grid m ∧ m^2 ≤ 6*#G ∧ #(G.image τ) ≤ classBound*m ∧
      ∀ p ∈ G, Represents (τ p) (B.u p.1) (B.v p.2) := by
  let B := windows hc hx hxP hm hr
  let F := table P x r
  let G := good m F
  obtain ⟨hmem,hmono⟩ := table_control hx hxP hr
  have sub : G ⊆ grid m := filter_subset _ _
  have many : m^2 ≤ 6 * #G :=
    many_good hD F (fun i j hi hj => (rank_lt_card (hmem i j (by omega) (by omega))).le)
      (fun i i' j j' h₁ h₂ h₃ h₄ => hmono i i' j j' h₁ (by omega) h₃ (by omega))
  have bound : #(G.image B.lengths) ≤ 10*m * (Nat.choose 73 5)^3 := by
    refine le_trans (count_lengths (A := P) ?_ ?_) (Nat.mul_le_mul_right _ hD)
    · intro l hl a
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.1 hl
      obtain ⟨hi,hj⟩ := mem_product.1 (sub hij)
      change i ∈ range m at hi
      change j ∈ range m at hj
      rw [mem_range] at hi hj
      intro b d hbd
      let k := 10*r-1-(j+d.val)
      let t := 10*r-1-(j+b.val)
      have lt : k < t := by unfold k t; omega
      have tm : t < M := by unfold t; omega
      have ne : x k ≠ x t := fun e => lt.ne (hx.injOn (lt.trans tm) tm e)
      have inc := dist_growth_right hx (i := i+a.val) (j := k) (j' := t)
        (by unfold k;omega) lt.le tm
      have pos := (dist_pos.2 ne).trans_le (dist_le_chainLength x lt.le)
      change dist (x (i+a.val)) (x k) < dist (x (i+a.val)) (x t)
      linarith
    · intro l hl
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.1 hl
      obtain ⟨hgrid,hw⟩ := mem_filter.1 hij
      obtain ⟨hi,hj⟩ := mem_product.1 hgrid
      change i ∈ range m at hi
      change j ∈ range m at hj
      rw [mem_range] at hi hj
      refine ⟨F i j,rank_lt_card (hmem i j (by omega) (by omega)),?_⟩
      intro a b
      have li : i+a.val < 5*r := by omega
      have rj : j+b.val < 5*r := by omega
      refine mem_filter.2 ⟨hmem _ _ li rj,mem_Icc.2 ⟨?_,?_⟩⟩
      · exact hmono _ _ _ _ (by omega) li (by omega) rj
      · have hh : F (i+a.val) (j+b.val) ≤ F (i+2) (j+4) :=
          hmono _ _ _ _ (by omega) (by omega) (by omega) (by omega)
        change F (i+2) (j+4) - F i j ≤ 72 at hw
        change F (i+a.val) (j+b.val) ≤ F i j + 72
        omega
  obtain ⟨τ,hτ,rep⟩ := B.shapes G sub bound
  exact ⟨B,G,τ,sub,many,hτ,rep⟩

end Fishburn.Quant
