import MettapediaFourColor.LocalPortOverlapEscape

/-!
# Selecting one total field in three specified Kempe classes
-/
namespace FourColor.Augment.Local.Port.Dual.Overlap
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided GoertzelV24TwoDefectParity
open Height.Flood Moment.Chamber Moment.Chamber.Layer Moment.Chamber.Layer.Batch
open Moment.Chamber.SideBit.Junction
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} {sph : BridgelessSphericalCubicMapData D.toRotationSystem}
  (g : Geometry G) {H K : SimpleGraph (Face D)} {a b c : Face D → F2}

variable {x : Face D} {y : Fin 3 ↪ Face D} {p : Fin 3 → Face D → Ink}
  {d : Fin 3 → Ink}

def ReachThree (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (x : Face D) (y : Fin 3 ↪ Face D) (a b : Fin 3 → Face D → F2) :=
  ∀ i, Relation.ReflTransGen (Meet D (Spoke (dual D sph) x (y i))) (a i) (b i)

include g in
theorem classes (hp : ∀ i, Vertex.Proper (Spoke (dual D sph) x (y i)) (p i))
    (nz : ∀ i, d i ≠ 0) :
    (∃ q, Vertex.Proper (dual D sph) q ∧
      ∀ i, Vertex.Route (Spoke (dual D sph) x (y i)) (p i) q) ↔
    ∃ b, ReachThree D sph x y (fun i => Batch.cut (d i) (p i)) b ∧
      EvenParts (Window D sph x y b) := by
  let u := Crown.ink 1
  let v := Crown.ink 2
  have n : u ≠ 0 := by decide +kernel
  have m : v ≠ 0 := by decide +kernel
  constructor
  · rintro ⟨q,h,r⟩
    refine ⟨fun _ => Batch.cut u q,fun i =>
      (path_iff g (sph := sph) spoke_le).mp (of_route (hp i) (nz i) n (r i)),?_⟩
    apply (test g _).mpr
    refine ⟨Batch.cut v q,fun i => ?_,cut_viable h m⟩
    have old : Vertex.Proper (Spoke (dual D sph) x (y i)) q := fun _ _ e => h e.1
    exact (Batch.transfer old n m (by decide +kernel)).mpr
      ⟨q,⟨n,old,old,fun _ => Or.inl rfl⟩,rfl⟩
  rintro ⟨b,t,ok⟩
  obtain ⟨c,w,h⟩ := (test g b).mp ok
  obtain ⟨q,r,z⟩ := (lift_bit m).mp h
  refine ⟨q,r,fun i => ?_⟩
  have proper : Vertex.Proper (Spoke (dual D sph) x (y i)) q := fun _ _ e => r e.1
  apply (same_class (hp i) proper (nz i) m).mpr
  rw [show Batch.cut v q = c from funext z]
  exact ((path_iff g (sph := sph) spoke_le).mpr (t i)).tail (w i)

include g in
theorem obstruction_three (hp : ∀ i, Vertex.Proper (Spoke (dual D sph) x (y i)) (p i))
    (nz : ∀ i, d i ≠ 0) :
    (¬∃ q, Vertex.Proper (dual D sph) q ∧
      ∀ i, Vertex.Route (Spoke (dual D sph) x (y i)) (p i) q) ↔
    ∀ b, ReachThree D sph x y (fun i => Batch.cut (d i) (p i)) b →
      ∃ S : Finset V, ¬Even S.card ∧ Sealed (Window D sph x y b) S := by
  rw [classes g hp nz]
  constructor
  · exact fun no b t => locked fun h => no ⟨b,t,h⟩
  rintro all ⟨b,t,ok⟩
  obtain ⟨_,bad,cl⟩ := all b t
  exact bad (sealed_count ok cl)

end
end FourColor.Augment.Local.Port.Dual.Overlap
