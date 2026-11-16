import MettapediaFourColor.NativeBandRemainingFaces
import MettapediaFourColor.NativeAnnulusRecognition
import MettapediaFourColor.CyclicBoundaryIndex

/-!
# Actual native triangular cells supply an annular cut

An injective array of oriented triangular cells supplies every cut-reading
condition. Interior stars, degree losses and induced face returns are proved
from those cells. The two ends are reindexed in opposite directions without
altering their actual vertices, so the cap-extraction theorem applies.
-/
namespace FourColor.NativeBandCells.Cells
open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalOverlap CylinderDarts BandStarGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V I : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] {G : SimpleGraph V} {rotation : Data G}
  {c : Equiv.Perm I} {k : ℕ} (s : NativeBandCells.Cells G rotation c k)

def boundaryIndex (side : Bool) : Perm I :=
  if side then CyclicBoundaryIndex.reverse c else Equiv.refl I

theorem boundaryIndex_step (side : Bool) (i : I) :
    boundaryIndex (c := c) side (c.symm i) = endStep c side (boundaryIndex (c := c) side i) := by
  cases side
  · rfl
  · exact CyclicBoundaryIndex.reverse_step c i

variable (noFixed : ∀ i, c i ≠ i)

def border (side : Bool) (i : I) : (G.induce (s.keep : Set V)).Dart :=
  s.rawBorder noFixed side (boundaryIndex (c := c) side i)

theorem border_vertices :
    Function.Injective (fun p : Bool × I => (s.border noFixed p.1 p.2).fst) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ same
  have pair : (a,boundaryIndex (c := c) a i) = (b,boundaryIndex (c := c) b j) :=
    s.ends_injective (congrArg Subtype.val same)
  have sides : a = b := congrArg Prod.fst pair
  subst b
  exact Prod.ext rfl ((boundaryIndex (c := c) a).injective (congrArg Prod.snd pair))

theorem border_domain (v : ↥s.keep) :
    (∃ side i, (s.border noFixed side i).fst = v) ↔
      ∃ side i, s.endPoint side i = v.val := by
  constructor
  · rintro ⟨side,i,same⟩
    exact ⟨side,boundaryIndex (c := c) side i,congrArg Subtype.val same⟩
  · rintro ⟨side,i,same⟩
    refine ⟨side,(boundaryIndex (c := c) side).symm i,Subtype.ext ?_⟩
    change s.endPoint side (boundaryIndex (c := c) side
      ((boundaryIndex (c := c) side).symm i)) = v.val
    rw [(boundaryIndex (c := c) side).apply_symm_apply]
    exact same

variable (positive : 0 < k) (tri : Triangular rotation)
  (cyclic : rotation.IsVertexwiseCyclic) (noDouble : ∀ i, c (c i) ≠ i)
  (root : I) (columns : ∀ i j, c.SameCycle i j)

def occurrence : NativeAnnulusRecognition.Reading (I := I) G rotation where
  keep := s.keep
  hole := s.hom (middle k (innerRow positive false),root)
  removed := s.near_deleted positive false root false
  outer := s.rawBorder noFixed false root
  step := c.symm
  root := root
  border := s.border noFixed
  vertices := s.border_vertices noFixed
  cyclic := fun i j => (columns i j).inv
  advance := by
    intro side i
    change _ = s.rawBorder noFixed side (boundaryIndex (c := c) side (c.symm i))
    rw [boundaryIndex_step]
    exact s.raw_advance positive tri noFixed _ side _
  returns := by
    intro d absent
    apply s.outside_triangular tri cyclic noFixed positive _ d
    intro side i same
    apply absent side ((boundaryIndex (c := c) side).symm i)
    change d = s.rawBorder noFixed side
      (boundaryIndex (c := c) side ((boundaryIndex (c := c) side).symm i))
    rwa [(boundaryIndex (c := c) side).apply_symm_apply]
  degrees := by
    intro v
    simpa only [s.border_domain noFixed] using s.kept_degree positive tri cyclic noFixed v
  removed_six := s.removed_six tri cyclic noFixed noDouble

def actualCap (sphere : SphericalSixStarSupply.Sphere G rotation)
    (low : ∀ v, 4 ≤ G.degree v) (side : Bool) :=
  (s.occurrence noFixed positive tri cyclic noDouble root columns).cap sphere low side

theorem actual_regions_disjoint (sphere : SphericalSixStarSupply.Sphere G rotation) :
    Disjoint ((s.occurrence noFixed positive tri cyclic noDouble root columns).region false)
      ((s.occurrence noFixed positive tri cyclic noDouble root columns).region true) :=
  (s.occurrence noFixed positive tri cyclic noDouble root columns).regions_disjoint sphere

theorem actual_regions_cover (sphere : SphericalSixStarSupply.Sphere G rotation)
    (v : V) (retained : v ∈ s.keep) :
    ∃ side, v ∈
      (s.occurrence noFixed positive tri cyclic noDouble root columns).region side :=
  (s.occurrence noFixed positive tri cyclic noDouble root columns).retained_covered sphere v retained

end
end FourColor.NativeBandCells.Cells
