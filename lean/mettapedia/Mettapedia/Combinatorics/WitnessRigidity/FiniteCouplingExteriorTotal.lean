import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsWiring
import Mettapedia.Combinatorics.WitnessRigidity.PercentDeficit
import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingExterior

/-!
# Combining exterior budgets over a partition
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct CrossRead SkipLaw SkipTrace SkipSparse SkipLoad ConflictHybrid
open scoped Classical BigOperators

noncomputable section

variable {I J C : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {s n l : ℕ} {S T : Finset I} {i j : I} {paint : I × I → C}

variable [Fintype J] {owner : I → J}

def link (G : I → I → Prop) (side : I → Bool) (owner : I → J) (j : J) :=
  outside G (part owner (right side) j) (part owner univ j)

omit [Fintype I] in
theorem part_count (owner : I → J) (S : Finset I) :
    ∑ j, (part owner S j).card = S.card :=
  (card_eq_sum_card_fiberwise (s := S) (t := univ) (f := owner)
    (fun _ _ => mem_univ _)).symm

theorem from_parts (owner : I → J) (G : I → I → Prop) (S : Finset I) :
    ∑ j, countTo G (part owner S j) univ = countTo G S univ := by
  simp_rw [from_vertex]
  exact sum_fiberwise S owner _

theorem total_exterior (hg : Host G side paint s) (hr : PercentRead.Rich G)
    (he : 2*(right side).card = Fintype.card I)
    (hu : ∀ j, (part owner univ j).card ≤ 100*s) :
    100000 * (right side).card ≤
      1000 * (∑ j, (link G side owner j).card) + 1003 * Fintype.card I := by
  have hh (j) (_ : j ∈ univ) :=
    exterior (S := part owner (right side) j) hg (filter_subset _ _)
      (show part owner (right side) j ⊆ part owner univ j from
        filter_subset_filter _ (subset_univ _)) (hu j)
  have hl := sum_le_sum hh
  simp only [sum_add_distrib,← mul_sum,from_parts,part_count,card_univ] at hl
  have ht := all_right hg.sym hg.across
  unfold PercentRead.Rich at hr
  unfold link
  omega

theorem even_right (m : ℕ) :
    2*(right (SkipHosts.color (V := Fin m))).card =
      Fintype.card (SkipHosts.Vertex (Fin m)) := by
  have he : right (SkipHosts.color (V := Fin m)) =
      (univ : Finset (Fin m)).image Sum.inl := by
    ext x;cases x <;> simp [mem_right,SkipHosts.color]
  rw [he,card_image_of_injective _ Sum.inl_injective]
  simp [SkipHosts.Vertex,two_mul]

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
