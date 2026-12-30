import Mettapedia.Combinatorics.WitnessRigidity.PricedLayersCapacity

/-!
# Initial segments of observations and the exact price of within-layer collisions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced.Layers
open Finset
open scoped Classical

noncomputable section

variable {W X P : Type*} [Preorder P]
variable {R : W → X → Prop} {p : W → X → P} {S T : Finset W}

variable {L : List (Finset W)} {w : W → ℕ} {b : ℕ}

variable {x : X} {d : P}

def hits (L : List (Finset W)) (U : Finset W) :=
  (L.map (fun T => if (U ∩ T).Nonempty then 1 else 0)).sum

def excess (L : List (Finset W)) (U : Finset W) :=
  (L.map (fun T => (U ∩ T).card - 1)).sum

theorem balance (L : List (Finset W)) (U : Finset W) :
    hits L U + excess L U = ∑ y ∈ U, uses L y := by
  rw [total]
  induction L with
  | nil => rfl
  | cons T L ih =>
    change ((if (U ∩ T).Nonempty then 1 else 0) + hits L U) +
      ((U ∩ T).card - 1 + excess L U) = (U ∩ T).card + (L.map (fun T => (U ∩ T).card)).sum
    rw [add_add_add_comm,ih]
    by_cases h : (U ∩ T).Nonempty
    · rw [ite_eq_left h,Nat.add_sub_of_le (card_pos.mpr h)]
    rw [ite_eq_right h,not_nonempty_iff_eq_empty.mp h]
    simp

theorem misses (he : ∀ y, uses L y = piece S (w y) y) {U : Finset W} (hu : U ⊆ S)
    (hb : ∑ y ∈ U, w y ≤ b) :
    b - hits L U = b - (∑ y ∈ U, w y) + excess L U := by
  have hh (y) (hy : y ∈ U) : uses L y = w y := by simp [he,piece,hu hy]
  have hl := balance L U
  rw [sum_congr rfl hh] at hl
  rw [← hl] at hb ⊢
  rw [← Nat.sub_sub]
  exact (Nat.sub_add_cancel (Nat.le_sub_of_add_le' hb)).symm

theorem seen (ht : T ⊆ S) :
    (test R p S x d ∩ T).Nonempty ↔ Within R p T x d := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,(mem_inter.mp hy).2,(mem_test.mp (mem_inter.mp hy).1).2⟩
  rintro ⟨y,hy,hx,hp⟩
  exact ⟨y,mem_inter.mpr ⟨mem_test.mpr ⟨ht hy,hx,hp⟩,hy⟩⟩

theorem initial (hs : ∀ T ∈ L, T ⊆ S) (hc : L.Pairwise (fun i j => Covers R p j i))
    {i j : Fin L.length} (hij : i < j)
    (h : (test R p S x d ∩ L.get j).Nonempty) :
    (test R p S x d ∩ L.get i).Nonempty := by
  have hh := List.pairwise_iff_get.mp hc i j hij
  exact (seen (hs _ (List.get_mem _ _))).mpr (covers_iff.mp hh x d
    ((seen (hs _ (List.get_mem _ _))).mp h))

end

end Mettapedia.Combinatorics.WitnessRigidity.Priced.Layers
