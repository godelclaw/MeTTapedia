import MettapediaFourColor.SubcubicRimColouring
import Mettapedia.GraphTheory.FourColor.SimpleGraphRotationSystem

/-!
# A face cover supplies the subcubic degree bound

Around a retained non-hub vertex, each spoke to another retained vertex
is followed by a spoke to a marked vertex. The cyclic rotation is
injective, so these two classes of spokes give the required bound.
This applies to a face-centre refinement even when some old spokes at
the marked hub have been restored.
-/

namespace FourColor.FaceCentreRimSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open SubcubicRimColouring

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (rotation : Data G) (core : V) (removed : Finset V)

def unmarked (v : V) : Prop := v ∉ removed ∧ v ≠ core

/-- In a triangular rotation the two consecutive spokes and their centre
read the vertices of a face. Each such face meets the marked set. -/
def face_cover : Prop := ∀ d : G.Dart,
  unmarked core removed d.fst → unmarked core removed d.snd →
  ¬ unmarked core removed (rotation.vertexRotation d).snd

theorem subcubic (cover : face_cover G rotation core removed)
    (degree_bound : ∀ v, unmarked core removed v → G.degree v ≤ 6)
    (v : Retained core removed) : (exterior G core removed).degree v ≤ 3 := by
  let H := exterior G core removed
  let start (w : H.neighborSet v) : G.Dart := ⟨(v.val,w.val.val),w.property⟩
  let turn (w : H.neighborSet v) : G.Dart := rotation.vertexRotation (start w)
  have turn_at (w : H.neighborSet v) : (turn w).fst = v.val :=
    rotation.vertexRotation_fst (start w)
  let a (w : H.neighborSet v) : G.neighborSet v.val := ⟨w.val.val,w.property⟩
  let b (w : H.neighborSet v) : G.neighborSet v.val :=
    ⟨(turn w).snd,turn_at w ▸ (turn w).adj⟩
  have a_into (w : H.neighborSet v) : unmarked core removed (a w).val := w.val.property
  have b_out (w : H.neighborSet v) : ¬ unmarked core removed (b w).val :=
    cover (start w) v.property w.val.property
  have a_inj : Function.Injective a := fun x y equal =>
    Subtype.ext (Subtype.ext (congrArg (fun w : G.neighborSet v.val => w.val) equal))
  have b_inj : Function.Injective b := by
    intro x y equal
    have same := rotation.vertexRotation.injective (SimpleGraph.Dart.ext (turn x) (turn y)
      (Prod.ext ((turn_at x).trans (turn_at y).symm) (congrArg Subtype.val equal)))
    exact a_inj (Subtype.ext (congrArg (fun d : G.Dart => d.snd) same))
  let embed : H.neighborSet v ⊕ H.neighborSet v → G.neighborSet v.val := Sum.elim a b
  have injective : Function.Injective embed := by
    rintro (x | x) (y | y) equal
    · exact congrArg Sum.inl (a_inj equal)
    · have h : (a x).val = (b y).val := congrArg Subtype.val equal
      exact (b_out y (by rw [← h]; exact a_into x)).elim
    · have h : (b x).val = (a y).val := congrArg Subtype.val equal
      exact (b_out x (by rw [h]; exact a_into y)).elim
    · exact congrArg Sum.inr (b_inj equal)
  have count := Fintype.card_le_of_injective embed injective
  simp only [Fintype.card_sum,SimpleGraph.card_neighborSet_eq_degree] at count
  have bound := degree_bound v.val v.property
  change H.degree v ≤ 3
  omega

end
end FourColor.FaceCentreRimSupply
