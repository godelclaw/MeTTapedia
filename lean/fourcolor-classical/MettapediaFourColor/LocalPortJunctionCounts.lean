import MettapediaFourColor.LocalPortJunctionTrace

/-!
# An exact geometric test for finishing a first assignment

No junctions, labels or choices in the second part are needed
to run this test. Count vertices in components of the union
of the assigned face boundaries. Count isolated vertices too.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}

def EvenParts (F : SimpleGraph V) :=
  ∀ i, Even (Finset.univ.filter (F.Reachable i)).card

theorem counts (F : SimpleGraph V) :
    Phase.Balanced F (fun _ => unitBit) ↔ EvenParts F := by
  unfold Phase.Balanced EvenParts
  apply forall_congr'
  intro i
  rw [Phase.Region.count_bit,← Finset.sum_const,Finset.sum_filter]
  apply iff_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> rfl

include sphere g in
theorem trace_iff (ok : OnPart (dualGraph D) A a) :
    (∃ c, whole D (paint A a c)) ↔ EvenParts (traceEdges D A) := by
  rw [← counts,← primal sphere g]
  constructor
  · rintro ⟨c,h⟩; exact ⟨c,read h⟩
  rintro ⟨c,h⟩; exact ⟨c,realize sphere ok h⟩

include sphere g in
theorem count_requests (five : CyclicallyFiveEdgeConnected G) (fr : Frame D A S a) :
    Balanced (request (rest (dualGraph D) A) S (tag D a)) ↔
      EvenParts (traceEdges D A) :=
  (decide_frame sphere g five fr).symm.trans (trace_iff sphere g fr.proper)

include g in
theorem one_piece {F : SimpleGraph V} (conn : F.Preconnected) : EvenParts F := by
  apply (counts F).mp
  intro i
  simp only [conn i,ite_true]
  exact Phase.total g (triangle_sum G)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
