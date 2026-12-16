/-
A monotone cross-distance matrix has quadratically many small-span 3 by 5 blocks.
The classification lemma classes35 and the convex-chain estimates are from the
Apache-licensed RareDistances library. The use here of a full table of variable
distance ranks is independent of assumptions about multiplicities.
-/
module

public import RareDistances.AnchorsAux4
public import RareDistances.Classes
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

open Finset RareDistances RareDistances.AnchorsAux
open scoped Classical

namespace Fishburn

/-- Sum the lengths of disjoint, ordered subintervals, allowing touching
endpoints. Only the integer ranks are involved. -/
theorem sum_gaps (f g : ℕ → ℕ) (n m : ℕ)
    (hfg : ∀ i < m, f i ≤ g i) (hu : ∀ i < m, g i ≤ n)
    (hstep : ∀ i, i+1 < m → g i ≤ f (i+1)) :
    ∑ i ∈ range m, (g i - f i) ≤ n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have old : ∑ i ∈ range m, (g i - f i) ≤ f m := by
      cases m with
      | zero => simp
      | succ k =>
        have all_le : ∀ i j, i ≤ j → j ≤ k+1 → g i ≤ g j := by
          intro i j hij
          induction j, hij using Nat.le_induction with
          | base => exact fun _ => le_rfl
          | succ j hij ihj =>
            intro hj
            exact (ihj (by omega)).trans ((hstep j (by omega)).trans (hfg (j+1) (by omega)))
        apply ih (f (k+1)) (fun i hi => hfg i (by omega)) _ (fun i hi => hstep i (by omega))
        intro i hi
        exact (all_le i k (by omega) (by omega)).trans (hstep k (by omega))
    rw [sum_range_succ]
    have hend := hfg m (by omega)
    have := hu m (by omega)
    omega

def grid (m : ℕ) : Finset (ℕ × ℕ) := range m ×ˢ range m

def spanRank (F : ℕ → ℕ → ℕ) (p : ℕ × ℕ) :=
  F (5*p.1+4) (5*p.2+4) - F (5*p.1) (5*p.2)

def narrow (m : ℕ) (F : ℕ → ℕ → ℕ) :=
  (grid m).filter (fun p => spanRank F p ≤ 1600)

theorem narrow_many {n m : ℕ} (hn : n ≤ 200*m) (F : ℕ → ℕ → ℕ)
    (hu : ∀ i j, i < 5*m → j < 5*m → F i j ≤ n)
    (hmono : ∀ i i' j j', i ≤ i' → i' < 5*m → j ≤ j' → j' < 5*m → F i j ≤ F i' j') :
    m^2 ≤ 2 * #(narrow m F) := by
  let v := fun i j => F (5*i+4) (5*j+4) - F (5*i) (5*j+4)
  let h := fun i j => F (5*i) (5*j+4) - F (5*i) (5*j)
  have sv : ∀ j < m, ∑ i ∈ range m, v i j ≤ n := by
    intro j hj
    exact sum_gaps (fun i => F (5*i) (5*j+4)) (fun i => F (5*i+4) (5*j+4)) n m
      (fun i hi => hmono _ _ _ _ (by omega) (by omega) le_rfl (by omega))
      (fun i hi => hu _ _ (by omega) (by omega))
      (fun i hi => hmono _ _ _ _ (by omega) (by omega) le_rfl (by omega))
  have sh : ∀ i < m, ∑ j ∈ range m, h i j ≤ n := by
    intro i hi
    exact sum_gaps (fun j => F (5*i) (5*j)) (fun j => F (5*i) (5*j+4)) n m
      (fun j hj => hmono _ _ _ _ le_rfl (by omega) (by omega) (by omega))
      (fun j hj => hu _ _ (by omega) (by omega))
      (fun j hj => hmono _ _ _ _ le_rfl (by omega) (by omega) (by omega))
  have bound : ∑ p ∈ grid m, spanRank F p ≤ m*n + m*n := by
    rw [grid, sum_product]
    calc
      _ ≤ ∑ i ∈ range m, ∑ j ∈ range m, (v i j + h i j) := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        dsimp [v,h,spanRank]
        omega
      _ = (∑ i ∈ range m, ∑ j ∈ range m, v i j) +
          (∑ i ∈ range m, ∑ j ∈ range m, h i j) := by simp only [sum_add_distrib]
      _ ≤ _ := by
        apply Nat.add_le_add
        · rw [sum_comm]
          simpa using (sum_le_sum (s := range m) (g := fun _ => n)
            (fun j hj => sv j (mem_range.1 hj)))
        · simpa using (sum_le_sum (s := range m) (g := fun _ => n)
            (fun i hi => sh i (mem_range.1 hi)))
  let bad := (grid m).filter (fun p => ¬ spanRank F p ≤ 1600)
  have bb : #bad * 1600 ≤ m*n+m*n := by
    calc
      _ = ∑ _p ∈ bad, 1600 := by simp
      _ ≤ ∑ p ∈ bad, spanRank F p := sum_le_sum fun _ hp =>
          (not_le.1 (mem_filter.1 hp).2).le
      _ ≤ ∑ p ∈ grid m, spanRank F p := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ _ := bound
  have eq : #(narrow m F) + #bad = m*m := by
    unfold narrow bad
    rw [card_filter_add_card_filter_not, grid, card_product, card_range]
  have hm : m*n ≤ 200*(m*m) := by
    exact (Nat.mul_le_mul_left m hn).trans_eq (by ring)
  rw [sq]
  omega

/-- Collinearity is impossible for three distinct extreme points. -/
theorem cross_ne {A : Finset ℂ} (hc : StrictConvexPosition (A : Set ℂ))
    {x y z : ℂ} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    cross (y-x) (z-x) ≠ 0 := by
  intro he
  obtain ⟨t,ht⟩ := exists_real_mul_of_cross_eq_zero (sub_ne_zero.2 hxy.symm) he
  rcases le_total t 0 with h | h
  · refine not_weighted hc hx hz hy hy hxz hxy hxy
      (α:=1) (β:=-t) (γ:=0) (by norm_num) (by linarith) le_rfl (by linarith) ?_
    push_cast
    linear_combination -ht
  rcases le_total t 1 with h' | h'
  · refine not_weighted hc hz hx hy hy hxz.symm hyz.symm hyz.symm
      (α:=1-t) (β:=t) (γ:=0) (by linarith) h le_rfl (by linarith) ?_
    push_cast
    linear_combination ht
  · refine not_weighted hc hy hz hx hx hyz hxy.symm hxy.symm
      (α:=1) (β:=t-1) (γ:=0) (by norm_num) (by linarith) le_rfl (by linarith) ?_
    push_cast
    linear_combination -ht

/-- Rows follow the chain, columns follow the other half backwards.
Larger ranks correspond to smaller distances. -/
noncomputable def table (A : Finset ℂ) (x : ℕ → ℂ) (m : ℕ) (i j : ℕ) :=
  RareDistances.rank A (dist (x i) (x (10*m - 1 - j)))

theorem table_control {A : Finset ℂ} {x : ℕ → ℂ} {M m : ℕ}
    (hx : IsChain M x) (hxA : ∀ i < M, x i ∈ A) (hm : 10*m ≤ M) :
    (∀ i j, i < 5*m → j < 5*m → dist (x i) (x (10*m - 1 - j)) ∈ distSet A) ∧
    (∀ i i' j j', i ≤ i' → i' < 5*m → j ≤ j' → j' < 5*m →
      table A x m i j ≤ table A x m i' j') := by
  have mem : ∀ i j, i < 5*m → j < 5*m → dist (x i) (x (10*m - 1 - j)) ∈ distSet A := by
    intro i j hi hj
    refine mem_distSet.2 ⟨_,hxA i (by omega),_,hxA (10*m-1-j) (by omega),?_,rfl⟩
    intro heq
    have e : i = 10*m-1-j := hx.injOn (show i < M by omega)
      (show 10*m-1-j < M by omega) heq
    omega
  refine ⟨mem,?_⟩
  intro i i' j j' hii hi' hjj hj'
  have left := dist_growth_left hx (i := 10*m - 1 - j) (j := i') (j' := i) hii
    (by omega) (by omega)
  rw [dist_comm _ (x i'),dist_comm _ (x i)] at left
  have right := dist_growth_right hx (i := i') (j := 10*m-1-j') (j' := 10*m-1-j)
    (by omega) (by omega) (by omega)
  have hle : dist (x i') (x (10*m-1-j')) ≤ dist (x i) (x (10*m-1-j)) := by
    linarith [chainLength_nonneg x i i',chainLength_nonneg x (10*m-1-j') (10*m-1-j)]
  unfold table
  rcases hle.eq_or_lt with he|hl
  · rw [he]
  · exact (rank_lt_rank (mem i j (by omega) (by omega)) hl).le

abbrev Shape := (Fin 3 → ℂ) × (Fin 5 → ℂ)

def Represents (G : Shape) (u : Fin 3 → ℂ) (v : Fin 5 → ℂ) : Prop :=
  ∃ a b : ℂ, ‖a‖ = 1 ∧ (∀ i, u i = a * G.1 i + b) ∧ (∀ k, v k = a * G.2 k + b)

def leftBlock (x : ℕ → ℂ) (i : ℕ) (k : Fin 3) := x (5*i + k.val)
def rightBlock (x : ℕ → ℂ) (m j : ℕ) (k : Fin 5) := x (10*m-1-(5*j+k.val))

/-- A bucket of at most 1601 consecutive distance ranks. -/
noncomputable def bucket (A : Finset ℂ) (r : ℕ) : Finset ℝ :=
  (distSet A).filter fun d => RareDistances.rank A d ∈ Icc r (r+1600)

theorem bucket_size (A : Finset ℂ) (r : ℕ) : #(bucket A r) ≤ 1601 := by
  have h : #(bucket A r) ≤ #(Icc r (r+1600)) :=
    card_le_card_of_injOn (RareDistances.rank A) (fun _ hd => (mem_filter.1 hd).2)
      (fun _ hd _ he heq => rank_injOn A (mem_filter.1 hd).1 (mem_filter.1 he).1 heq)
  rw [Nat.card_Icc] at h
  omega

/-- Linearly many possible shapes for a quadratic-size subset of the block table. -/
theorem compressed_table :
    ∃ C : ℕ, 0 < C ∧ ∀ (A : Finset ℂ) (m M : ℕ) (x : ℕ → ℂ),
      StrictConvexPosition (A : Set ℂ) → IsChain M x → (∀ i < M, x i ∈ A) →
      10*m ≤ M → #A ≤ 200*m → #(distSet A) ≤ #A →
      ∃ (G : Finset (ℕ × ℕ)) (τ : ℕ × ℕ → Shape), G ⊆ grid m ∧
      m^2 ≤ 2 * #G ∧ #(G.image τ) ≤ C*m ∧
      ∀ p ∈ G, Represents (τ p) (leftBlock x p.1) (rightBlock x m p.2) := by
  obtain ⟨c,hc⟩ := classes35
  refine ⟨200*(c*1601^15+1),by positivity,?_⟩
  intro A m M x hA hx hxA hm hn hD
  obtain ⟨hmemb,hmono⟩ := table_control hx hxA hm
  let F := table A x m
  let G := narrow m F
  have sub : G ⊆ grid m := filter_subset _ _
  have many : m^2 ≤ 2 * #G :=
    narrow_many hn F (fun i j hi hj => (rank_lt_card (hmemb i j hi hj)).le.trans hD) hmono
  choose R hR hrep using fun r => hc (bucket A r)
  let allR := (range #A).biUnion R
  have cr : #allR ≤ 200*(c*1601^15+1)*m := by
    calc
      _ ≤ #(range #A) * (c*1601^15+1) := by
        refine card_biUnion_le_card_mul _ _ _ fun r _ => (hR r).trans ?_
        have hb := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (bucket_size A r) 15)
        exact hb.trans (Nat.le_succ _)
      _ ≤ (200*m)*(c*1601^15+1) := by rw [card_range]; exact Nat.mul_le_mul_right _ hn
      _ = _ := by ac_rfl
  have ok : ∀ p ∈ G, ∃ Z ∈ allR, Represents Z (leftBlock x p.1) (rightBlock x m p.2) := by
    rintro ⟨i,j⟩ hp
    obtain ⟨hp0,hw⟩ := mem_filter.1 hp
    obtain ⟨hi,hj⟩ := mem_product.1 hp0
    simp only [mem_range] at hi hj
    change i < m at hi
    change j < m at hj
    have li : ∀ a : Fin 3, 5*i+a.val < 5*m := fun a => by omega
    have rj : ∀ b : Fin 5, 5*j+b.val < 5*m := fun b => by omega
    have linj : Function.Injective (leftBlock x i) := by
      intro a b e
      have he : 5*i+a.val = 5*i+b.val := hx.injOn
        (show 5*i+a.val < M by omega) (show 5*i+b.val < M by omega) e
      exact Fin.ext (by omega)
    have rinj : Function.Injective (rightBlock x m j) := by
      intro a b e
      have he : 10*m-1-(5*j+a.val) = 10*m-1-(5*j+b.val) := hx.injOn
        (show 10*m-1-(5*j+a.val) < M by omega)
        (show 10*m-1-(5*j+b.val) < M by omega) e
      exact Fin.ext (by omega)
    have memR : ∀ k, rightBlock x m j k ∈ A := fun k => hxA (10*m-1-(5*j+k.val)) (by omega)
    have nc : ∀ a b d : Fin 5, a < b → b < d →
        cross (rightBlock x m j b - rightBlock x m j a)
          (rightBlock x m j d - rightBlock x m j a) ≠ 0 :=
      fun a b d hab hbd => cross_ne hA (memR a) (memR b) (memR d)
        (rinj.ne hab.ne) (rinj.ne (hab.trans hbd).ne) (rinj.ne hbd.ne)
    let r := F (5*i) (5*j)
    have hr : r < #A := (rank_lt_card (hmemb (5*i) (5*j) (by omega) (by omega))).trans_le hD
    have all : ∀ a b, dist (leftBlock x i a) (rightBlock x m j b) ∈ bucket A r := by
      intro a b
      apply mem_filter.2
      refine ⟨hmemb _ _ (li a) (rj b), mem_Icc.2 ⟨?_,?_⟩⟩
      · exact hmono _ _ _ _ (by omega) (li a) (by omega) (rj b)
      · have hle : F (5*i+a.val) (5*j+b.val) ≤ F (5*i+4) (5*j+4) :=
          hmono _ _ _ _ (by omega) (by omega) (by omega) (by omega)
        change F (5*i+4) (5*j+4) - r ≤ 1600 at hw
        change F (5*i+a.val) (5*j+b.val) ≤ r + 1600
        omega
    obtain ⟨Z,hZ,hrepZ⟩ := hrep r (leftBlock x i) (rightBlock x m j) linj nc all
    exact ⟨Z,mem_biUnion.2 ⟨r,mem_range.2 hr,hZ⟩,hrepZ⟩
  choose! τ hτ hτrep using ok
  exact ⟨G,τ,sub,many,(card_le_card (image_subset_iff.2 hτ)).trans cr,hτrep⟩

end Fishburn
