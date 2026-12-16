/-
Sliding (and possibly overlapping) 3 by 5 windows in a monotone distance
table. The sorted rows encode the fifteen marked lengths by three sets.
-/
module

public import Fishburn.Table
public import Mathlib.Order.WellFounded
public import Mathlib.Data.Finset.Powerset

@[expose] public section

open Finset RareDistances RareDistances.AnchorsAux RareDistances.K35Classes
open scoped Classical

namespace Fishburn.Quant

theorem sliding (m k n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < m, f i ≤ f (i+k))
    (ht : ∀ i < k, f (m+i) ≤ n) :
    ∑ i ∈ range m, (f (i+k)-f i) ≤ k*n := by
  have e : (∑ i ∈ range m, (f (i+k)-f i)) + ∑ i ∈ range m, f i =
      ∑ i ∈ range m, f (k+i) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => (Nat.sub_add_cancel (hf i (mem_range.1 hi))).trans
      (congrArg f (add_comm _ _))
  have b : ∑ i ∈ range k, f (m+i) ≤ k*n := by
    simpa using (sum_le_sum (s := range k) (g := fun _ => n) (f := fun i => f (m+i))
      (fun i hi => ht i (mem_range.1 hi)))
  have p := sum_range_add f m k
  have q := sum_range_add f k m
  rw [add_comm k m] at q
  omega

def spread (F : ℕ → ℕ → ℕ) (p : ℕ × ℕ) := F (p.1+2) (p.2+4) - F p.1 p.2

def good (m : ℕ) (F : ℕ → ℕ → ℕ) := (grid m).filter fun p => spread F p ≤ 72

theorem many_good {n m : ℕ} (hn : n ≤ 10*m) (F : ℕ → ℕ → ℕ)
    (hu : ∀ i j, i < m+4 → j < m+4 → F i j ≤ n)
    (hmono : ∀ i i' j j', i ≤ i' → i' < m+4 → j ≤ j' → j' < m+4 → F i j ≤ F i' j') :
    m^2 ≤ 6 * #(good m F) := by
  let v := fun i j => F (i+2) (j+4) - F i (j+4)
  let h := fun i j => F i (j+4) - F i j
  have sv : ∀ j < m, ∑ i ∈ range m, v i j ≤ 2*n := by
    intro j hj
    exact sliding m 2 n (fun i => F i (j+4))
      (fun i hi => hmono _ _ _ _ (by omega) (by omega) le_rfl (by omega))
      (fun i hi => hu _ _ (by omega) (by omega))
  have sh : ∀ i < m, ∑ j ∈ range m, h i j ≤ 4*n := by
    intro i hi
    exact sliding m 4 n (F i)
      (fun j hj => hmono _ _ _ _ le_rfl (by omega) (by omega) (by omega))
      (fun j hj => hu _ _ (by omega) (by omega))
  have bound : ∑ p ∈ grid m, spread F p ≤ m*(2*n) + m*(4*n) := by
    rw [grid,sum_product]
    calc
      _ ≤ ∑ i ∈ range m, ∑ j ∈ range m, (v i j + h i j) := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        dsimp [v,h,spread]
        omega
      _ = (∑ i ∈ range m, ∑ j ∈ range m, v i j) +
          (∑ i ∈ range m, ∑ j ∈ range m, h i j) := by simp only [sum_add_distrib]
      _ ≤ _ := by
        apply Nat.add_le_add
        · rw [sum_comm]
          simpa using (sum_le_sum (s := range m) (g := fun _ => 2*n)
            (fun j hj => sv j (mem_range.1 hj)))
        · simpa using (sum_le_sum (s := range m) (g := fun _ => 4*n)
            (fun i hi => sh i (mem_range.1 hi)))
  let bad := (grid m).filter fun p => ¬ spread F p ≤ 72
  have bb : #bad * 72 ≤ 60*(m*m) := by
    calc
      _ = ∑ _p ∈ bad, 72 := by simp
      _ ≤ ∑ p ∈ bad, spread F p := sum_le_sum fun _ hp => (not_le.1 (mem_filter.1 hp).2).le
      _ ≤ ∑ p ∈ grid m, spread F p := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ _ := bound.trans (by nlinarith [Nat.mul_le_mul_left m hn])
  have eq : #(good m F) + #bad = m*m := by
    unfold good bad
    rw [card_filter_add_card_filter_not,grid,card_product,card_range]
  rw [sq]
  omega

abbrev Lengths := Fin 3 × Fin 5 → ℝ

noncomputable def rows (l : Lengths) (i : Fin 3) := univ.image (fun j : Fin 5 => l (i,j))

theorem rows_inj {l l' : Lengths} (a : ∀ i, StrictAnti (fun j : Fin 5 => l (i,j)))
    (b : ∀ i, StrictAnti (fun j : Fin 5 => l' (i,j))) (e : rows l = rows l') :
    l = l' := by
  funext ⟨i,j⟩
  have h := congrArg (fun f : Fin 3 → Finset ℝ => (↑(f i) : Set ℝ)) e
  have eq : (fun k : Fin 5 => l (i,k)) = (fun k : Fin 5 => l' (i,k)) := by
    apply ((a i).range_inj_of_wellFoundedGT (b i)).1
    simpa [rows] using h
  exact congrFun eq j

noncomputable def band (A : Finset ℂ) (r : ℕ) : Finset ℝ :=
  (distSet A).filter fun d => RareDistances.rank A d ∈ Icc r (r+72)

theorem band_size (A : Finset ℂ) (r : ℕ) : #(band A r) ≤ 73 := by
  have h : #(band A r) ≤ #(Icc r (r+72)) :=
    card_le_card_of_injOn (RareDistances.rank A) (fun _ hd => (mem_filter.1 hd).2)
      (fun _ hd _ he heq => rank_injOn A (mem_filter.1 hd).1 (mem_filter.1 he).1 heq)
  rw [Nat.card_Icc] at h
  omega

theorem count_lengths {A : Finset ℂ} {L : Finset Lengths}
    (hs : ∀ l ∈ L, ∀ i, StrictAnti (fun j : Fin 5 => l (i,j)))
    (hb : ∀ l ∈ L, ∃ r < #(distSet A), ∀ i j, l (i,j) ∈ band A r) :
    #L ≤ #(distSet A) * (Nat.choose 73 5)^3 := by
  let S := fun r => Fintype.piFinset (fun _ : Fin 3 => powersetCard 5 (band A r))
  refine le_trans (card_le_card_of_injOn (t := (range #(distSet A)).biUnion S) rows ?_
    (fun l h l' h' e => rows_inj (hs l h) (hs l' h') e)) ?_
  · intro l hl
    obtain ⟨r,hr,h⟩ := hb l hl
    refine mem_biUnion.2 ⟨r,mem_range.2 hr,Fintype.mem_piFinset.2 ?_⟩
    intro i
    refine mem_powersetCard.2 ⟨image_subset_iff.2 (fun j _ => h i j),?_⟩
    rw [rows,card_image_of_injective _ (hs l hl i).injective,card_univ,Fintype.card_fin]
  · refine (card_biUnion_le_card_mul _ _ ((Nat.choose 73 5)^3) ?_).trans (by rw [card_range])
    intro r _
    rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,card_powersetCard]
    exact Nat.pow_le_pow_left (Nat.choose_le_choose 5 (band_size A r)) 3

end Fishburn.Quant
