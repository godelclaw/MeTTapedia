import MettapediaFourColor.LocalPortEndGeometry

/-!
# Consequences for strict gain

The jump component is fixed by the geometry. Its complement may
now contain two large faces in arbitrary positions or many large
faces subject to a local restriction on length-three paths.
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


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}

namespace EndPiece

open Junction.Opposite

def Far (G : SimpleGraph V) (H : V → Prop) : Prop :=
  (∀ ⦃i j⦄, H i → H j → ¬G.Adj i j) ∧
  ∀ ⦃i j v w⦄, H i → H j → i ≠ j → G.Adj i v → G.Adj v w → ¬ G.Adj w j

include sphere g in
theorem separated (five : CyclicallyFiveEdgeConnected G)
    (s : Cover D A) (few : Far (residual D A) (large D A)) : TaitColorable G := by
  apply arbitrary sphere g five s (t := fun _ => 0)
  · exact ⟨fun _ _ i j e => (few.1 i j e).elim,fun _ _ _ _ _ => rfl⟩
  intro _ _ _ _ _ _ w _ _
  exact few.2 w.first w.second w.ab w.xa.symm w.xy w.yb

abbrev missed (D : Data G) (x : Face D) :=
  pins (large D ((jumps D).Reachable x))

theorem mem_missed : y ∈ missed D x ↔
    ¬ (jumps D).Reachable x y ∧ 8 ≤ (Dual.rim D y).card := mem_pins

include sphere g in
theorem gain_two (five : CyclicallyFiveEdgeConnected G) (state : Narrow G r W)
    (sep : ¬ (jumps D).Preconnected) (odd : ¬ Even (Dual.rim D x).card)
    (few : (missed D x).card ≤ 2) : ∃ q, Better G r q := by
  obtain ⟨_,ok,_⟩ := up_to_two sphere g five (odd_component sphere g odd sep) few
  exact sound_gain g state ok

include sphere g in
theorem necessary (five : CyclicallyFiveEdgeConnected G) (state : Narrow G r W)
    (stall : ¬∃ q, Better G r q) (sep : ¬ (jumps D).Preconnected)
    (odd : ¬ Even (Dual.rim D x).card) :
    3 ≤ (missed D x).card ∧
    ∀ y ∈ missed D x, Even (Dual.rim D y).card ∧
      ∀ z, ¬ Even (Dual.rim D z).card → ¬ (jumps D).Reachable z y := by
  have s := odd_component sphere g odd sep
  refine ⟨Nat.le_of_not_gt (fun h => stall (gain_two sphere g five state sep odd
    (Nat.le_of_lt_succ h))),?_⟩
  intro y m
  have off := (mem_missed.mp m).1
  exact ⟨even_outside s off,fun _ u a => off ((odd_forced s u).trans a)⟩

end EndPiece


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
