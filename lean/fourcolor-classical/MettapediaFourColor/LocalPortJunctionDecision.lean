import MettapediaFourColor.LocalPortJunctionEquations

/-!
# Deciding completion without prescribed junction bits

This test retains the entire first assignment. Every negative
answer contains a finite closed walk of requests with sum one.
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

include sphere g in
theorem decide_frame (five : CyclicallyFiveEdgeConnected G) (fr : Frame D A S a) :
    (∃ c, whole D (paint A a c)) ↔ Balanced (request (rest (dualGraph D) A) S (tag D a)) := by
  rw [← reduction]
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c,(criterion sphere g five fr).mp ⟨c,h,fun _ _ => rfl⟩⟩
  rintro ⟨k,ok⟩
  obtain ⟨c,h,_⟩ := (criterion sphere g five fr).mpr ok
  exact ⟨_,h⟩

include sphere g in
theorem obstruction (five : CyclicallyFiveEdgeConnected G) (fr : Frame D A S a) :
    (¬∃ c, whole D (paint A a c)) ↔
      ∃ i, Trip (request (rest (dualGraph D) A) S (tag D a)) i i 1 := by
  rw [decide_frame sphere g five fr]
  constructor
  · intro no
    unfold Balanced at no
    push Not at no
    obtain ⟨i,d,p,b⟩ := no
    exact ⟨i,(show ∀ x : F2, x ≠ 0 → x = 1 by decide +kernel) d b ▸ p⟩
  rintro ⟨i,p⟩ ok
  exact one_ne_zero (ok p)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
