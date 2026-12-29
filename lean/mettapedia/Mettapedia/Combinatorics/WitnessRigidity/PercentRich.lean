import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsExistence
import Mettapedia.Combinatorics.WitnessRigidity.PercentPlenty

/-!
# Locally sparse hosts with arbitrarily small fixed degree deficit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipSparse SkipLoad SkipHosts
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] {σ : Wiring V} {k d : ℕ}

def deficientWiring (V : Type*) [Fintype V] (d : ℕ) :=
  univ.filter fun σ : Wiring V => Fintype.card V < d * (collisions σ).card

theorem deficient_count (V : Type*) [Fintype V] (hd : 0 < d)
    (hm : 40000 * d ≤ Fintype.card V) :
    2 * (deficientWiring V d).card ≤ Fintype.card (Wiring V) := by
  have hh := sum_le_sum (s := deficientWiring V d) (f := fun _ => Fintype.card V)
    (g := fun σ => d * (collisions σ).card) (fun _ h => (mem_filter.mp h).2.le)
  rw [sum_const,smul_eq_mul,← mul_sum] at hh
  have hv := (sum_le_sum_of_subset (subset_univ (deficientWiring V d))
    (f := fun σ => (collisions σ).card)).trans (total_collisions V (by omega))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 20000*d by positivity)
  calc
    _ = (deficientWiring V d).card * (40000*d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hm
    _ ≤ _ := hh
    _ ≤ _ := Nat.mul_le_mul_left d hv
    _ = _ := by ring

theorem deficit_rate (hh : σ ∉ deficientWiring V d) :
    100 * d * Fintype.card (Vertex V) ≤
      d * (arcs (adj σ)).card + Fintype.card (Vertex V) := by
  have he : d * (collisions σ).card ≤ Fintype.card V := by
    by_contra! h
    exact hh (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hc : (uniqueSlots σ).card ≤ (univ.image (arc σ)).card := by
    rw [← card_image_of_injOn (unique_arc σ)]
    exact card_le_card (image_mono (arc σ) (subset_univ (uniqueSlots σ)))
  have hi := card_image_le (s := collisions σ) (f := Prod.fst)
  rw [uniqueSlots,card_sdiff_of_subset (subset_univ _),card_univ] at hc
  have hr := dense_arcs σ
  rw [Fintype.card_prod,Fintype.card_fin] at hc
  have hu : 100 * Fintype.card (Vertex V) ≤
      (arcs (adj σ)).card + 2 * (collisions σ).card := by
    rw [Fintype.card_sum]
    omega
  have hw := Nat.mul_le_mul_left d hu
  rw [Nat.mul_add,mul_left_comm d 2,mul_left_comm d 100] at hw
  rw [Nat.mul_assoc]
  have hv : Fintype.card (Vertex V) = Fintype.card V + Fintype.card V := Fintype.card_sum
  omega

theorem rich_host (V : Type*) [Fintype V] {k : ℕ} (hm : 400000000000 ≤ Fintype.card V)
    (hk : dilation * (10101*k) ≤ Fintype.card V) :
    ∃ (σ : Wiring V) (f : Vertex V × Vertex V → Dye), Host (adj σ) color f k ∧ Rich (adj σ) := by
  have hh : (deficientWiring V 10000000 ∪ crowded V k).card <
      (univ : Finset (Wiring V)).card := by
    have hu := deficient_count V (by decide : 0 < 10000000) hm
    have hv := sparse_count V (by omega) hk
    have hl := card_union_le (deficientWiring V 10000000) (crowded V k)
    have hp : 0 < Fintype.card (Wiring V) := Fintype.card_pos
    rw [card_univ]
    omega
  obtain ⟨σ,_,hn⟩ := exists_mem_notMem_of_card_lt_card hh
  have hs := sparse (show σ ∉ crowded V k from fun h => hn (mem_union_right _ h))
  obtain ⟨f,hf⟩ := paint hs _ (Subset.refl _)
  have he := deficit_rate (show σ ∉ deficientWiring V 10000000 from
    fun h => hn (mem_union_left _ h))
  exact ⟨σ,f,⟨hs,sides σ,half σ,by omega,matching (sides σ) hf⟩,he⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
