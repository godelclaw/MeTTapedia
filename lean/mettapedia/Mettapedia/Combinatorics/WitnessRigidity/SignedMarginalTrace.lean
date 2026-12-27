import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalRadius

/-!
# Restriction to fewer coordinates cannot increase the price
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

theorem coefficient_unique (F : Visible V) {f : Finset V → ℤ}
    (hu : ∀ s, ∑ t ∈ supersets s, f t = if F s then 1 else 0) : f = coefficient F := by
  funext s
  simpa only [hu,mul_ite,mul_one,mul_zero,← mobius] using (inversion f s).symm

theorem upper_fibre (f : Finset V → ℤ) (g : Finset V → Finset V) (s : Finset V) :
    (∑ t ∈ supersets s, ∑ u ∈ univ with g u = t, f u) =
      ∑ u ∈ univ with s ⊆ g u, f u := by
  have he (u : Finset V) : g u ∈ supersets s ↔ s ⊆ g u := by simp [supersets]
  rw [← sum_fiberwise_of_maps_to (g := g)
    (fun u hu => (he u).mpr (mem_filter.mp hu).2) f]
  apply sum_congr rfl
  intro t ht
  apply sum_congr _ (fun _ _ => rfl)
  ext u
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun h => ⟨(he u).mp (h.symm ▸ ht),h⟩,And.right⟩

theorem trace_coefficient (F : Visible V) (t : Finset V) :
    coefficient (F ⊓ principal t) =
      fun s => ∑ u ∈ univ with u ∩ t = s, coefficient F u := by
  symm
  apply coefficient_unique
  intro s
  rw [upper_fibre]
  by_cases hs : s ⊆ t
  · have hh (u : Finset V) : s ⊆ u ∩ t ↔ s ⊆ u :=
      ⟨fun h => Subset.trans h inter_subset_left,fun h => subset_inter h hs⟩
    simp only [hh]
    have he : (F ⊓ principal t) s ↔ F s := and_iff_left hs
    simp only [he]
    exact upper_sum F s
  · have hh (u : Finset V) : ¬ s ⊆ u ∩ t := fun h =>
      hs (Subset.trans h inter_subset_right)
    have he : ¬ (F ⊓ principal t) s := fun h => hs h.2
    simp [hh,he]

theorem trace_price (F : Visible V) (t : Finset V) :
    price (F ⊓ principal t) ≤ price F := by
  unfold price
  rw [trace_coefficient,← sum_fiberwise univ (fun u => u ∩ t)
    (fun u => |coefficient F u|)]
  apply sum_le_sum
  intro s _
  exact abs_sum_le_sum_abs _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
