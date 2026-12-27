import Mettapedia.Combinatorics.WitnessRigidity.InvariantMaskCovers

/-!
# The sign total at each reachable covered set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.InvariantMask
open Finset OrderedBlocks BlockMobius Equiv CycleMask
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

def classes (f : I → I) := ((targets f).image (label f)).card

theorem subtotal {f : I → I} {s : Finset I} (a : feasible f s) :
    (∑ p ∈ (families I).filter (fun p => passes p f) with cover p = s, weight p) =
      (-1:ℤ)^(s.card + classes f) := by
  have v := signed_observer ℤ (d := s) (f := label f) (A := saturated s (label f))
    (fun _ _ _ => Iff.rfl)
  rw [fixed_image a] at v
  rw [fibre a,classes,← v,exactCost,evaluate,ordered,sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases e : s \ cover p = ∅ <;> simp [e,weight]

def possible (f : I → I) := univ.filter (feasible f)

theorem split (f : I → I) (g : Finset I → ℤ) :
    (∑ p ∈ (families I).filter (fun p => passes p f), weight p * g (cover p)) =
    ∑ s ∈ possible f, (-1:ℤ)^(s.card + classes f) * g s := by
  have a : ∀ p ∈ (families I).filter (fun p => passes p f), cover p ∈ possible f :=
    fun p h => mem_filter.mpr ⟨mem_univ _,sandwiched (mem_filter.mp h).2⟩
  rw [← sum_fiberwise_of_maps_to a]
  apply sum_congr rfl
  intro s hs
  rw [← subtotal (mem_filter.mp hs).2,sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

end

end Mettapedia.Combinatorics.WitnessRigidity.InvariantMask
