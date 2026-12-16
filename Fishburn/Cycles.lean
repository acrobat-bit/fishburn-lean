/-
Double counting on frames, with all losses explicit.
The maps in a family need not act on every frame.
-/
module

public import Fishburn.Frame

@[expose] public section

open Finset RareDistances RareDistances.AnchorsAux
open scoped Classical

namespace Fishburn.Quant.Frames

variable {P : Finset ℂ} {m : ℕ} (F : Frames P m)

abbrev Pair := ℕ × ℕ
abbrev Arm := Pair × Pair
abbrev Cycle := Arm × Arm

def Has (g u : ℕ) : Prop := ∃ y < m, F.Maps g u y

noncomputable def dest (g u : ℕ) : ℕ := if h : F.Has g u then h.choose else 0

theorem dest_spec {g u : ℕ} (h : F.Has g u) :
    F.dest g u < m ∧ F.Maps g u (F.dest g u) := by
  rw [dest,dite_eq_left h]
  exact h.choose_spec

noncomputable def edges := (grid m).filter fun p => F.Has p.1 p.2

noncomputable def arms := (F.edges ×ˢ F.edges).filter fun t => t.1.2 = t.2.2

noncomputable def key (t : Arm) : Pair := (t.2.1,F.dest t.1.1 t.1.2)

noncomputable def cycles := (F.arms ×ˢ F.arms).filter fun q => F.key q.1 = F.key q.2

theorem edges_spec {p : Pair} (h : p ∈ F.edges) :
    p.1 < m ∧ p.2 < m ∧ F.dest p.1 p.2 < m ∧ F.Maps p.1 p.2 (F.dest p.1 p.2) := by
  obtain ⟨hg,he⟩ := mem_filter.1 h
  obtain ⟨ha,hb⟩ := mem_product.1 hg
  exact ⟨mem_range.1 ha,mem_range.1 hb,F.dest_spec he⟩

/-- Cauchy–Schwarz first over the shared source u and then over (h,g(u)). -/
theorem cs : #F.edges^4 ≤ m^4 * #F.cycles := by
  have h₁ : #F.edges^2 ≤ m * #F.arms := by
    refine (sq_card_le_card_image_mul F.edges Prod.snd).trans (Nat.mul_le_mul_right _ ?_)
    refine (card_le_card (t := range m) (image_subset_iff.2 ?_)).trans (card_range _).le
    exact fun _ h => mem_range.2 (F.edges_spec h).2.1
  have h₂ : #F.arms^2 ≤ m^2 * #F.cycles := by
    refine (sq_card_le_card_image_mul F.arms F.key).trans (Nat.mul_le_mul_right _ ?_)
    refine (card_le_card (t := grid m) (image_subset_iff.2 ?_)).trans (by
      rw [grid,card_product,card_range,sq])
    intro t ht
    obtain ⟨h,h'⟩ := mem_product.1 (mem_filter.1 ht).1
    exact mem_product.2 ⟨mem_range.2 (F.edges_spec h').1,mem_range.2 (F.edges_spec h).2.2.1⟩
  calc
    _ = (#F.edges^2)^2 := by ring
    _ ≤ (m * #F.arms)^2 := Nat.pow_le_pow_left h₁ _
    _ = m^2 * #F.arms^2 := by ring
    _ ≤ m^2 * (m^2 * #F.cycles) := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

noncomputable def bucket (q : Cycle) : Pair × ℕ :=
  ((q.1.1.1,q.2.1.1),F.dest q.1.2.1 q.1.2.2)

noncomputable def group (g f w : ℕ) := F.cycles.filter (fun q => F.bucket q = ((g,f),w))

def entry (g f h u v : ℕ) : Cycle := (((g,u),(h,u)),((f,v),(h,v)))

structure Cell (g f w h u v : ℕ) : Prop where
  gm : g < m
  fm : f < m
  hm : h < m
  um : u < m
  vm : v < m
  zm : F.dest h v < m
  gu : F.Maps g u (F.dest g u)
  fv : F.Maps f v (F.dest g u)
  hu : F.Maps h u w
  hv : F.Maps h v (F.dest h v)

theorem bucket_mem {q : Cycle} (h : q ∈ F.cycles) : F.bucket q ∈ grid m ×ˢ range m := by
  obtain ⟨ht,hs⟩ := mem_product.1 (mem_filter.1 h).1
  obtain ⟨ht₁,ht₂⟩ := mem_product.1 (mem_filter.1 ht).1
  obtain ⟨hs₁,_⟩ := mem_product.1 (mem_filter.1 hs).1
  exact mem_product.2 ⟨mem_product.2 ⟨mem_range.2 (F.edges_spec ht₁).1,
    mem_range.2 (F.edges_spec hs₁).1⟩,mem_range.2 (F.edges_spec ht₂).2.2.1⟩

theorem group_data {g f w : ℕ} {q : Cycle} (h : q ∈ F.group g f w) :
    ∃ i u v, q = entry g f i u v ∧ F.Cell g f w i u v := by
  rcases q with ⟨⟨⟨g',u⟩,⟨i,u'⟩⟩,⟨⟨f',v⟩,⟨j,v'⟩⟩⟩
  simp only [group,cycles,arms,mem_filter,mem_product,key,bucket,Prod.mk.injEq] at h
  rcases h with ⟨⟨⟨⟨⟨hg,hi⟩,rfl⟩,⟨⟨hf,hj⟩,rfl⟩⟩,rfl,he⟩,⟨rfl,rfl⟩,rfl⟩
  obtain ⟨gm,um,_,gu⟩ := F.edges_spec hg
  obtain ⟨im,_,_,hu⟩ := F.edges_spec hi
  obtain ⟨fm,vm,_,fv⟩ := F.edges_spec hf
  obtain ⟨_,_,zm,hv⟩ := F.edges_spec hj
  exact ⟨_,_,_,rfl,gm,fm,im,um,vm,zm,gu,he.symm ▸ fv,hu,hv⟩

variable {F} {g f w h u v h' u' v' : ℕ}

theorem Cell.eq_of_h (c : F.Cell g f w h u v) (d : F.Cell g f w h' u' v') (e : h = h') :
    entry g f h u v = entry g f h' u' v' := by
  subst h'
  have hu := F.same_input c.um d.um c.hu d.hu
  subst u'
  have hv := F.same_input c.vm d.vm c.fv d.fv
  subst v'
  rfl

theorem Cell.eq_of_u (c : F.Cell g f w h u v) (d : F.Cell g f w h' u' v') (e : u = u') :
    entry g f h u v = entry g f h' u' v' := by
  subst u'
  exact c.eq_of_h d (F.same_move c.hm d.hm c.um c.hu d.hu)

theorem Cell.common (c : F.Cell g f w h u v) (d : F.Cell g f w h' u' v') :
    F.dest h v = F.dest h' v' := by
  apply F.rigid c.zm d.zm
  intro k
  apply mul_left_cancel₀ (F.an f)
  rw [F.conjugate c.gu c.fv c.hu c.hv k,F.conjugate d.gu d.fv d.hu d.hv k]

end Fishburn.Quant.Frames

namespace Fishburn.Quant.Frames

variable {P : Finset ℂ} {m : ℕ} (F : Frames P m)

/-- The diagonal g=f has at most one cycle per h when w is fixed. -/
theorem diagonal (g f w : ℕ) : #(F.group g f w) ≤ m := by
  refine le_trans (card_le_card_of_injOn (t := range m) (fun q : Cycle => q.1.2.1) ?_ ?_)
    (card_range _).le
  · intro q hq
    obtain ⟨i,u,v,rfl,c⟩ := F.group_data hq
    exact mem_range.2 c.hm
  · intro q hq t ht he
    obtain ⟨i,u,v,rfl,c⟩ := F.group_data hq
    obtain ⟨j,l,s,rfl,d⟩ := F.group_data ht
    exact c.eq_of_h d he

/-- Away from the diagonal, the initial points selected by a fiber of
the map to (g,f,w) lie on a common circle, with no repetitions. -/
theorem off_diagonal (g f w : ℕ) (ne : g ≠ f) :
    ∃ r : ℝ, #(F.group g f w) ≤ #(P.filter fun p => dist p (F.center g f) = r) := by
  rcases (F.group g f w).eq_empty_or_nonempty with h|⟨q,hq⟩
  · exact ⟨0,by simp [h]⟩
  obtain ⟨i,u,v,rfl,c⟩ := F.group_data hq
  have hn := F.different_rotations c.gm c.fm c.um c.vm ne c.gu c.fv
  refine ⟨‖F.x (F.dest i v) 0 - F.x w 0‖ / ‖F.a g - F.a f‖,
    card_le_card_of_injOn (fun p : Cycle => F.x p.1.1.2 0) ?_ ?_⟩
  · intro t ht
    obtain ⟨j,l,s,rfl,d⟩ := F.group_data ht
    refine mem_filter.2 ⟨F.inside l d.um 0,?_⟩
    rw [c.common d]
    exact F.radius_eq hn d.gu d.fv d.hu d.hv
  · intro p hp t ht he
    obtain ⟨k,a,b,rfl,e⟩ := F.group_data hp
    obtain ⟨j,l,s,rfl,d⟩ := F.group_data ht
    exact e.eq_of_u d (F.first e.um d.um he)

theorem cycle_bound {U : ℕ}
    (hu : ∀ o : ℂ, ∀ r : ℝ, #(P.filter fun p => dist p o = r) ≤ U) :
    #F.cycles ≤ m^3 * (U+1) := by
  have part : ∀ g f w, #(F.group g f w) ≤ U + if f = g then m else 0 := by
    intro g f w
    by_cases e : f = g
    · rw [ite_eq_left e]
      exact (F.diagonal g f w).trans (Nat.le_add_left _ _)
    · rw [ite_eq_right e,add_zero]
      obtain ⟨r,hr⟩ := F.off_diagonal g f w (Ne.symm e)
      exact hr.trans (hu _ _)
  rw [card_eq_sum_card_fiberwise (f := F.bucket) (t := grid m ×ˢ range m)
    (fun _ h => F.bucket_mem h),grid,sum_product]
  simp only [sum_product]
  calc
    _ ≤ ∑ g ∈ range m, ∑ f ∈ range m, ∑ _w ∈ range m, (U + if f = g then m else 0) :=
      sum_le_sum fun g _ => sum_le_sum fun f _ => sum_le_sum fun w _ => part g f w
    _ = ∑ _g ∈ range m, m * (m * U + m) := by
      refine sum_congr rfl fun g hg => ?_
      rw [sum_comm]
      simp [sum_add_distrib,hg]
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]; ring

/-- The family has many incidences if m² ≤ K|E|. This forces a frame
starting on a circle containing at least m/K⁴−1 starting points. -/
theorem count {U K : ℕ} (hm : 0 < m) (hE : m^2 ≤ K * #F.edges)
    (hu : ∀ o : ℂ, ∀ r : ℝ, #(P.filter fun p => dist p o = r) ≤ U) :
    m ≤ K^4 * (U+1) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m^7 by positivity)
  calc
    m^7 * m = (m^2)^4 := by ring
    _ ≤ (K * #F.edges)^4 := Nat.pow_le_pow_left hE _
    _ = K^4 * #F.edges^4 := mul_pow _ _ _
    _ ≤ K^4 * (m^4 * #F.cycles) := Nat.mul_le_mul_left _ F.cs
    _ ≤ K^4 * (m^4 * (m^3 * (U+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (F.cycle_bound hu))
    _ = _ := by ring

end Fishburn.Quant.Frames
