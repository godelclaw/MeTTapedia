import MettapediaFourColor.NativeBandDegreeLoss
import MettapediaFourColor.InducedRotationReturn

/-!
# The two actual boundary returns of a native triangular band

At either end, three consecutive ambient corners cross precisely the two
deleted interior neighbours. Their first retained return is the next dart
around that end. The two ends retain their opposite column orientations.
-/
namespace FourColor.NativeBandCells.Cells
open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open CylinderDarts BandStarGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V I : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] {G : SimpleGraph V} {rotation : Data G}
  {c : Equiv.Perm I} {k : ℕ} (s : NativeBandCells.Cells G rotation c k)

def endStep (c : Perm I) (side : Bool) : Perm I := if side then c else c.symm

theorem end_adjacent (noFixed : ∀ i, c i ≠ i) (side : Bool) (i : I) :
    G.Adj (s.endPoint side i) (s.endPoint side (endStep c side i)) := by
  apply s.hom.map_rel
  cases side
  · change (CyclicBandFold.graph c k).Adj (endRow false,i) (endRow false,c.symm i)
    refine ⟨?_,Or.inr (Or.inl ⟨rfl,(c.apply_symm_apply i).symm⟩)⟩
    intro equal
    have columns := congrArg (fun p : Row k × I => p.2) equal
    exact noFixed i ((congrArg c columns).trans (c.apply_symm_apply i))
  · change (CyclicBandFold.graph c k).Adj (endRow true,i) (endRow true,c i)
    exact ⟨CyclicBandFold.rel_distinct c noFixed (Or.inl ⟨rfl,rfl⟩),
      Or.inl (Or.inl ⟨rfl,rfl⟩)⟩

def rawBorder (noFixed : ∀ i, c i ≠ i) (side : Bool) (i : I) :
    (G.induce (s.keep : Set V)).Dart :=
  ⟨(⟨s.endPoint side i,s.end_kept side i⟩,
    ⟨s.endPoint side (endStep c side i),s.end_kept side _⟩),s.end_adjacent noFixed side i⟩

theorem step_of_corner {a b : G.Dart}
    (corner : Corner rotation a.fst a.snd b.snd) (source : b.fst = a.fst) :
    rotation.vertexRotation a = b := by
  obtain ⟨edge1,edge2,step⟩ := corner
  calc
    _ = rotation.vertexRotation ⟨(a.fst,a.snd),edge1⟩ :=
      congrArg rotation.vertexRotation (Dart.ext _ _ (Prod.ext rfl rfl))
    _ = ⟨(a.fst,b.snd),edge2⟩ := step
    _ = b := Dart.ext _ _ (Prod.ext source.symm rfl)

variable (positive : 0 < k) (tri : Triangular rotation)
  (noFixed : ∀ i, c i ≠ i)

theorem middle_last : middle k (innerRow positive true) = CylinderDarts.lower (Fin.last k) := by
  apply Fin.ext
  change (k-1)+1 = k
  omega

theorem upper_first : CylinderDarts.upper (0 : Band k) = middle k (innerRow positive false) := by
  apply Fin.ext
  simp [CylinderDarts.upper,middle,innerRow]

include positive tri in
theorem left_return (outer : (G.induce (s.keep : Set V)).Dart) (i : I) :
    (InducedSphericalRotation.data G rotation s.keep outer).toRotationSystem.phi
      (s.rawBorder noFixed false i) = s.rawBorder noFixed false (c.symm i) := by
  let q := c.symm i
  let first : G.Dart := ⟨(s.endPoint false q,s.near positive false q false),
    s.near_adjacent positive noFixed false q false⟩
  let second : G.Dart := ⟨(s.endPoint false q,s.near positive false q true),
    s.near_adjacent positive noFixed false q true⟩
  change (InducedSphericalRotation.data G rotation s.keep outer).vertexRotation
    (s.rawBorder noFixed false i).symm = s.rawBorder noFixed false q
  apply InducedRotationReturn.next_three G rotation s.keep outer _ _ first second
  · apply step_of_corner <;> try rfl
    change Corner rotation (s.endPoint false q) (s.endPoint false i)
      (s.near positive false q false)
    simpa only [CylinderDarts.lower_zero,upper_first positive,endPoint,endRow,near,q,
      Bool.false_eq_true,ite_false,c.apply_symm_apply] using
      ((s.lower (0 : Band k) q).rotate rotation tri).rotate rotation tri
  · apply step_of_corner <;> try rfl
    change Corner rotation (s.endPoint false q) (s.near positive false q false)
      (s.near positive false q true)
    simpa only [CylinderDarts.lower_zero,upper_first positive,endPoint,endRow,near,
      Bool.false_eq_true,ite_false,ite_true,c.apply_symm_apply] using
      s.upper (0 : Band k) (c.symm q)
  · apply step_of_corner <;> try rfl
    change Corner rotation (s.endPoint false q) (s.near positive false q true)
      (s.endPoint false (c.symm q))
    simpa only [CylinderDarts.lower_zero,upper_first positive,endPoint,endRow,near,
      Bool.false_eq_true,ite_false,ite_true,c.apply_symm_apply] using
      s.lower (0 : Band k) (c.symm q)
  · exact s.near_deleted positive false q false
  · exact s.near_deleted positive false q true

include positive tri in
theorem right_return (outer : (G.induce (s.keep : Set V)).Dart) (i : I) :
    (InducedSphericalRotation.data G rotation s.keep outer).toRotationSystem.phi
      (s.rawBorder noFixed true i) = s.rawBorder noFixed true (c i) := by
  let q := c i
  let first : G.Dart := ⟨(s.endPoint true q,s.near positive true q false),
    s.near_adjacent positive noFixed true q false⟩
  let second : G.Dart := ⟨(s.endPoint true q,s.near positive true q true),
    s.near_adjacent positive noFixed true q true⟩
  change (InducedSphericalRotation.data G rotation s.keep outer).vertexRotation
    (s.rawBorder noFixed true i).symm = s.rawBorder noFixed true q
  apply InducedRotationReturn.next_three G rotation s.keep outer _ _ first second
  · apply step_of_corner <;> try rfl
    change Corner rotation (s.endPoint true q) (s.endPoint true i)
      (s.near positive true q false)
    simpa only [CylinderDarts.upper_last,endPoint,endRow,near,q,
      Bool.false_eq_true,ite_true,ite_false,middle_last positive] using
      (s.upper (Fin.last k) i).rotate rotation tri
  · apply step_of_corner <;> try rfl
    change Corner rotation (s.endPoint true q) (s.near positive true q false)
      (s.near positive true q true)
    simpa only [CylinderDarts.upper_last,endPoint,endRow,near,
      Bool.false_eq_true,ite_true,ite_false,middle_last positive] using
      (s.lower (Fin.last k) q).rotate rotation tri
  · apply step_of_corner <;> try rfl
    change Corner rotation (s.endPoint true q) (s.near positive true q true)
      (s.endPoint true (c q))
    simpa only [CylinderDarts.upper_last,endPoint,endRow,near,
      Bool.false_eq_true,ite_true,ite_false,middle_last positive] using
      ((s.upper (Fin.last k) q).rotate rotation tri).rotate rotation tri
  · exact s.near_deleted positive true q false
  · exact s.near_deleted positive true q true

include positive tri in
theorem raw_advance (outer : (G.induce (s.keep : Set V)).Dart) (side : Bool) (i : I) :
    (InducedSphericalRotation.data G rotation s.keep outer).toRotationSystem.phi
      (s.rawBorder noFixed side i) = s.rawBorder noFixed side (endStep c side i) := by
  cases side
  · exact s.left_return positive tri noFixed outer i
  · exact s.right_return positive tri noFixed outer i

end
end FourColor.NativeBandCells.Cells
