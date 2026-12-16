/-
Combining the sorted-window estimate with the frame count. The result is
a circle containing at least 10^(-105) of the vertices when 4D ≤ 3n.
-/
module

public import Fishburn.Blocks
public import Fishburn.Cycles

@[expose] public section

open Finset RareDistances RareDistances.AnchorsAux
open scoped Classical

namespace Fishburn.Quant
namespace Blocks

variable {P : Finset ℂ} {m : ℕ} (B : Blocks P m)

noncomputable def family (i : ℕ) : Frames P m where
  convex := B.convex
  x := B.v
  inside := B.mem
  distinct := B.right
  first := B.rinj
  a g := (motion B.u (i,g)).1
  b g := (motion B.u (i,g)).2
  unit _ := motion_norm _ _
  unique g hg f hf ha hb := by
    have a := motion_first B.u (i,g)
    have b := motion_first B.u (i,f)
    rw [ha,hb] at a
    exact B.linj hg hf (a.symm.trans b)

theorem match_all {i g j t : ℕ} {Z : Shape} (hi : i < m)
    (h : Represents Z (B.u i) (B.v j)) (h' : Represents Z (B.u g) (B.v t)) :
    (B.family i).Maps g j t := by
  obtain ⟨a,b,ha,hu,hv⟩ := h
  obtain ⟨a',b',ha',hu',hv'⟩ := h'
  intro k
  exact motion_maps (u := B.u) (v := fun q _ => B.v q k)
    (i := i) (i' := g) (j := j) (j' := t) (Z := (Z.1, fun _ => Z.2 k))
    ((B.left i hi).ne (by decide))
    ⟨a,b,ha,hu,fun _ => hv k⟩ ⟨a',b',ha',hu',fun _ => hv' k⟩

theorem pair_count {G : Finset (ℕ × ℕ)} {τ : ℕ × ℕ → Shape} (sub : G ⊆ grid m)
    (rep : ∀ p ∈ G, Represents (τ p) (B.u p.1) (B.v p.2)) :
    #((G ×ˢ G).filter fun q => τ q.1 = τ q.2) ≤
      ∑ i ∈ range m, #(B.family i).edges := by
  let E := (G ×ˢ G).filter fun q => τ q.1 = τ q.2
  have data : ∀ q ∈ E, q.1.1 < m ∧ q.1.2 < m ∧ q.2.1 < m ∧ q.2.2 < m ∧
      (B.family q.1.1).Maps q.2.1 q.1.2 q.2.2 := by
    intro q hq
    obtain ⟨h,he⟩ := mem_filter.1 hq
    obtain ⟨h₁,h₂⟩ := mem_product.1 h
    obtain ⟨hi,hj⟩ := mem_product.1 (sub h₁)
    obtain ⟨hg,ht⟩ := mem_product.1 (sub h₂)
    have r := rep q.2 h₂
    rw [← he] at r
    exact ⟨mem_range.1 hi,mem_range.1 hj,mem_range.1 hg,mem_range.1 ht,
      B.match_all (mem_range.1 hi) (rep q.1 h₁) r⟩
  change #E ≤ _
  rw [card_eq_sum_card_fiberwise (f := fun q => q.1.1) (t := range m)
    (fun q hq => mem_range.2 (data q hq).1)]
  refine sum_le_sum fun i _ => ?_
  refine card_le_card_of_injOn (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.2.1,q.1.2)) ?_ ?_
  · intro q hq
    obtain ⟨h,he⟩ := mem_filter.1 hq
    obtain ⟨_,hj,hg,ht,hmap⟩ := data _ h
    rw [he] at hmap
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 hg,mem_range.2 hj⟩,_,ht,hmap⟩
  · intro q hq s hs he
    obtain ⟨h,e⟩ := mem_filter.1 hq
    obtain ⟨h',e'⟩ := mem_filter.1 hs
    obtain ⟨_,_,_,ht,hmap⟩ := data _ h
    obtain ⟨_,_,_,ht',hmap'⟩ := data _ h'
    change (q.2.1,q.1.2) = (s.2.1,s.1.2) at he
    have eg := (Prod.ext_iff.1 he).1
    have ej := (Prod.ext_iff.1 he).2
    have ei : q.1.1 = s.1.1 := e.trans e'.symm
    rw [ei,eg,ej] at hmap
    exact Prod.ext (Prod.ext ei ej)
      (Prod.ext eg (B.rinj ht ht' ((hmap 0).symm.trans (hmap' 0))))

theorem dense (hm : 0 < m) {G : Finset (ℕ × ℕ)} {τ : ℕ × ℕ → Shape} (sub : G ⊆ grid m)
    (many : m^2 ≤ 6*#G) (small : #(G.image τ) ≤ classBound*m)
    (rep : ∀ p ∈ G, Represents (τ p) (B.u p.1) (B.v p.2)) :
    ∃ i, m^2 ≤ (36*classBound) * #(B.family i).edges := by
  obtain ⟨i,_,hi⟩ := exists_max_image (range m) (fun i => #(B.family i).edges)
    (nonempty_range_iff.2 hm.ne')
  have h := B.pair_count sub rep
  have avg : #((G ×ˢ G).filter fun q => τ q.1 = τ q.2) ≤ m * #(B.family i).edges :=
    h.trans (by simpa using sum_le_sum hi)
  refine ⟨i,Nat.le_of_mul_le_mul_left ?_ (show 0 < m^2 by positivity)⟩
  calc
    _ ≤ (6*#G)^2 := by rw [← sq]; exact Nat.pow_le_pow_left many _
    _ = 36 * #G^2 := by ring
    _ ≤ 36 * (#(G.image τ) * #((G ×ˢ G).filter fun q => τ q.1 = τ q.2)) :=
      Nat.mul_le_mul_left _ (sq_card_le_card_image_mul G τ)
    _ ≤ 36 * ((classBound*m) * (m * #(B.family i).edges)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul small avg)
    _ = _ := by ring

end Blocks

theorem coefficient : 26 * (36*classBound)^4 ≤ 10^105 := by
  unfold classBound
  rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial,Nat.factorial]

theorem big_circle (A : Finset ℂ) (hn : 10^106 ≤ #A)
    (hA : StrictConvexPosition (A : Set ℂ)) (hD : 4 * #(distSet A) ≤ 3 * #A) :
    ∃ (o : ℂ) (r : ℝ), #A ≤ 10^105 * #(A.filter fun p => dist p o = r) := by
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
  let m := (#A+12)/13
  have ar : #A ≤ 13*m := by unfold m; omega
  have hm : 0 < m := by omega
  obtain ⟨B,G,τ,sub,many,small,rep⟩ := compress hA hx hxA (m := m) (r := (m+8)/5)
    (by omega) (by unfold m; omega) (by omega)
  obtain ⟨i,dense⟩ := B.dense hm sub many small rep
  by_contra! h
  let U := (#A-1)/(10^105)
  have hu : ∀ o : ℂ, ∀ r : ℝ, #(A.filter fun p => dist p o = r) ≤ U := by
    intro o r
    have e := h o r
    unfold U
    omega
  have hu' : U+1 ≤ 2*U := by unfold U; omega
  have fin : #A ≤ 10^105 * U := by
    calc
      _ ≤ 13*m := ar
      _ ≤ 13*((36*classBound)^4 * (U+1)) := Nat.mul_le_mul_left _ ((B.family i).count hm dense hu)
      _ ≤ 13*((36*classBound)^4 * (2*U)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu')
      _ = 26 * (36*classBound)^4 * U := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ coefficient
  unfold U at fin
  omega

end Fishburn.Quant

#print axioms Fishburn.Quant.big_circle
