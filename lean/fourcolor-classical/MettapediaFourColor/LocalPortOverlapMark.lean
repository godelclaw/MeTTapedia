import MettapediaFourColor.LocalPortOverlapEnds

/-!
# One endpoint suffices on an opened edge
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

variable {x y : V} {p : Face D → Ink} {d : Ink}

theorem ext_le : exterior D x y ≤ dual D sph := by
  rintro _ _ ⟨_,m,_,rfl,rfl⟩
  exact ⟨m,rfl,rfl⟩

theorem marked (b : Face D → F2) :
    Except (available D (dual D sph) b) (available D (exterior D x y) b) x y := by
  rintro i j ⟨e,ok⟩ no
  let m : G.Dart := ⟨(i,j),e⟩
  have h := (required m).mp no
  have eq : m.edge = s(x,y) := by
    by_contra ne
    exact ok ⟨Dual.link D sph ne,h.2⟩
  exact Sym2.eq_iff.mp eq

def Apart (F : SimpleGraph V) (x y : V) :=
  ¬ F.Reachable x y ∧ ¬ Even (part F x).card ∧ ¬ Even (part F y).card ∧
    ∀ z, ¬ F.Reachable x z → ¬ F.Reachable y z → Even (part F z).card

theorem apart {F L : SimpleGraph V} (ok : EvenParts L) (gap : Except F L x y)
    (miss : ¬EvenParts F) : Apart F x y := by
  have l := odd_away ok gap miss
  have r := odd_away ok gap.swap miss
  have t := crossing ok gap (sealed_part F x) l
  refine ⟨fun h => ?_,l,r,fun z a b => ?_⟩
  · exact t.elim (fun v => v.2 (member.mpr h)) (fun v => v.2 (member.mpr (.refl _)))
  by_contra no
  exact (crossing ok gap (sealed_part F z) no).elim
    (fun v => a (member.mp v.1).symm) (fun v => b (member.mp v.1).symm)

include g in
theorem endpoint (hp : Viable (exterior D x y) b) :
    Viable (dual D sph) b ↔ Even (part (available D (dual D sph) b) x).card := by
  rw [single g (sph := sph) le_rfl]
  exact ⟨fun h => h x,fun h => Classical.byContradiction fun no =>
    odd_away ((single g (sph := sph) ext_le).mp hp) (marked b) no h⟩

end
end FourColor.Augment.Local.Port.Dual.Overlap
