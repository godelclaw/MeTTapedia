import MettapediaFourColor.SixTipFanRecognition

/-!
# Whole-graph recognition of the fan with one six-valent tip

The exterior retains every original vertex and edge not belonging to the
hub and ten active petals. Complete ordinary stars determine every
attachment, while the chordless link determines every inner adjacency.
The resulting evaluation is an isomorphism of entire graphs.
-/
namespace FourColor.SixTipFanModel

open SimpleGraph PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation
open ClosedElevenFanRecognition (Exterior keep)
open ClosedElevenFanModel (slot nativePetal equiv hub_exterior)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

private theorem slot_row : ∀ p q : Petal 5, (cycleGraph 11).Adj
    ⟨(slot p).val + 1,by omega⟩ ⟨(slot q).val + 1,by omega⟩ ↔ row p q := by
  decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 11) (tri : Triangular rotation)
  (five : ∀ i : Fin 11, i ≠ 0 → G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 6) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)

abbrev ports : Fin 12 → Exterior rotation d :=
  SixTipFanRecognition.port rotation d cyclic arity tri five six sphere low

set_option maxHeartbeats 1600000 in
-- Read the ten complete petal stars and retain the same exterior labels.
include five in
theorem petal_exterior (p : Petal 5) (v : Exterior rotation d) :
    G.Adj (nativePetal rotation d p) v.val ↔
      v ∈ attachments (ports rotation d cyclic arity tri five six sphere low (tip (m := 5)))
        (ports rotation d cyclic arity tri five six sphere low (tip (m := 5)))
        (ports rotation d cyclic arity tri five six sphere low ∘ hat (m := 5))
        (ports rotation d cyclic arity tri five six sphere low ∘ free (m := 5)) p := by
  constructor
  · intro edge
    rcases SingleSixRimStars.neighbours_five rotation d cyclic arity tri five six
      ⟨(slot p).val + 1,by omega⟩ (by
        intro equal
        have value := congrArg Fin.val equal
        change (slot p).val + 1 = 0 at value
        omega) v.val edge with next | hub | previous | left | right
    all_goals rcases p with ⟨i,b⟩; fin_cases i <;> cases b
    all_goals first
      | exact (v.property.1 hub).elim
      | exact (v.property.2 0 next).elim
      | exact (v.property.2 1 next).elim
      | exact (v.property.2 2 next).elim
      | exact (v.property.2 3 next).elim
      | exact (v.property.2 4 next).elim
      | exact (v.property.2 5 next).elim
      | exact (v.property.2 6 next).elim
      | exact (v.property.2 7 next).elim
      | exact (v.property.2 8 next).elim
      | exact (v.property.2 9 next).elim
      | exact (v.property.2 0 previous).elim
      | exact (v.property.2 1 previous).elim
      | exact (v.property.2 2 previous).elim
      | exact (v.property.2 3 previous).elim
      | exact (v.property.2 4 previous).elim
      | exact (v.property.2 5 previous).elim
      | exact (v.property.2 6 previous).elim
      | exact (v.property.2 7 previous).elim
      | exact (v.property.2 8 previous).elim
      | exact (v.property.2 9 previous).elim
      | exact Or.inl (Subtype.ext left)
      | exact Or.inl (Subtype.ext right)
      | exact Or.inr (Or.inl (Subtype.ext left))
      | exact Or.inr (Or.inl (Subtype.ext right))
      | exact Or.inr (Or.inr ⟨rfl,Subtype.ext previous⟩)
      | exact Or.inr (Or.inr ⟨rfl,Subtype.ext next⟩)
  · rcases p with ⟨i,b⟩
    fin_cases i <;> cases b <;> rcases v with ⟨v,hv⟩
    all_goals rintro (same | same | ⟨last,same⟩)
    all_goals try norm_num at last
    all_goals first
      | exact (same ▸ (SingleSixRimStars.inner_corner rotation d cyclic arity tri
          five six _ (by decide)).1)
      | exact (same ▸ (SingleSixRimStars.last_corner rotation d cyclic arity tri five six _).1)
      | exact (same ▸ (SingleSixRimGeometry.supplied rotation d cyclic arity tri
          sphere low five six.le _ _).mpr
          (by decide +kernel))

abbrev Model := ClosedPairedFanConstant.graph (m := 5)
  (H := SixTipFanRecognition.graph (G := G) rotation d)
  (ports rotation d cyclic arity tri five six sphere low)

def iso : Model rotation d cyclic arity tri five six sphere low ≃g G where
  toEquiv := equiv rotation d cyclic arity
  map_rel_iff' := by
    rintro (u | (_ | p)) (v | (_ | q))
    · rfl
    · change G.Adj u.val d.fst ↔
        u = ports rotation d cyclic arity tri five six sphere low (tip (m := 5)) ∨
        u = ports rotation d cyclic arity tri five six sphere low (tip (m := 5)) ∨
        u = ports rotation d cyclic arity tri five six sphere low (tip (m := 5))
      simp only [or_self,Subtype.ext_iff]
      exact (G.adj_comm u.val d.fst).trans (hub_exterior rotation d cyclic arity u)
    · exact (G.adj_comm u.val (nativePetal rotation d q)).trans
        (petal_exterior rotation d cyclic arity tri five six sphere low q u)
    · change G.Adj d.fst v.val ↔
        v = ports rotation d cyclic arity tri five six sphere low (tip (m := 5)) ∨
        v = ports rotation d cyclic arity tri five six sphere low (tip (m := 5)) ∨
        v = ports rotation d cyclic arity tri five six sphere low (tip (m := 5))
      simp only [or_self,Subtype.ext_iff]
      exact hub_exterior rotation d cyclic arity v
    · exact iff_false_intro (G.loopless.irrefl _)
    · exact iff_true_intro (EvenWheelBoundaryReading.petal_adjacent rotation d _)
    · exact petal_exterior rotation d cyclic arity tri five six sphere low p v
    · exact iff_true_intro (EvenWheelBoundaryReading.petal_adjacent rotation d _).symm
    · change G.Adj (nativePetal rotation d p) (nativePetal rotation d q) ↔ row p q
      dsimp only [nativePetal]
      rw [SingleSixRimGeometry.supplied rotation d cyclic arity tri sphere low five six.le]
      exact slot_row p q


end
end FourColor.SixTipFanModel
