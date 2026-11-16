import MettapediaFourColor.CappedBandGeometry
import MettapediaFourColor.CyclicBandFold

/-! # Complete band edges in the native capped sphere -/
namespace FourColor.CappedBand
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open IndexedTriangularDisk CylinderDarts
open GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
variable {I : Type*} {V E : Bool → Type*}
  [Fintype I] [DecidableEq I]
  [∀ side, Fintype (V side)] [∀ side, DecidableEq (V side)]
  [∀ side, Fintype (E side)] [∀ side, DecidableEq (E side)]
  (c : Perm I) (R : ∀ side, RotationSystem (V side) (E side))
  (caps : ∀ side, Cap (R side) (capStep c side)) (root : I)
  (noFixed : ∀ i, c i ≠ i) (k : ℕ)

abbrev primal := rotationPrimalGraph (system c R caps k root noFixed)

theorem face_adj (d : Dart (I := I) R k) :
    (primal c R caps root noFixed k).Adj (source c R caps k d)
      (source c R caps k (face R k d)) := by
  refine ⟨d,rfl,?_⟩
  exact reverse_source_target c R caps k d

theorem vertical (r : Band k) (i : I) :
    (primal c R caps root noFixed k).Adj
      (rowVertex c R caps k (lower r) i) (rowVertex c R caps k (upper r) i) := by
  simpa [source,face] using face_adj c R caps root noFixed k (.inr (((false,r),1),i))

theorem diagonal (r : Band k) (i : I) :
    (primal c R caps root noFixed k).Adj
      (rowVertex c R caps k (lower r) (c i)) (rowVertex c R caps k (upper r) i) := by
  simpa [source,face] using face_adj c R caps root noFixed k (.inr (((true,r),0),i))

theorem horizontal (r : Row k) (i : I) :
    (primal c R caps root noFixed k).Adj
      (rowVertex c R caps k r i) (rowVertex c R caps k r (c i)) := by
  by_cases last : r.val = k+1
  · have same : r = Fin.last (k+1) := Fin.ext last
    subst r
    simpa [source,face,upper_last] using
      face_adj c R caps root noFixed k (.inr (((true,Fin.last k),1),i))
  · let b : Band k := ⟨r.val,by have bound := r.isLt; omega⟩
    have same : lower b = r := Fin.ext rfl
    rw [← same]
    exact (face_adj c R caps root noFixed k (.inr (((false,b),0),i))).symm

theorem band_rel {v w : CyclicBandFold.Vertex k I} (edge : CyclicBandFold.rel c k v w) :
    (primal c R caps root noFixed k).Adj
      (rowVertex c R caps k v.1 v.2) (rowVertex c R caps k w.1 w.2) := by
  rcases v with ⟨r,i⟩
  rcases w with ⟨s,j⟩
  rcases edge with ⟨rfl,rfl⟩ | ⟨next,columns⟩
  · exact horizontal c R caps root noFixed k r i
  · change r.val+1 = s.val at next
    let b : Band k := ⟨r.val,by have bound := s.isLt; omega⟩
    have lower : lower b = r := Fin.ext rfl
    have upper : upper b = s := Fin.ext next
    rw [← lower,← upper]
    rcases columns with same | same
    · rw [same]
      exact vertical c R caps root noFixed k b i
    · rw [same]
      exact diagonal c R caps root noFixed k b j

def bandHom : CyclicBandFold.graph c k →g primal c R caps root noFixed k where
  toFun v := rowVertex c R caps k v.1 v.2
  map_rel' := by
    intro v w edge
    rcases edge with ⟨_,direct | reverse⟩
    · exact band_rel c R caps root noFixed k direct
    · exact (band_rel c R caps root noFixed k reverse).symm

include noFixed in
theorem band_point_adj (d : BandDart k I) :
    (CyclicBandFold.graph c k).Adj (bandPoint c k d)
      (bandPoint c k ((d.1.1,d.1.2+1),d.2)) := by
  refine ⟨band_point_distinct c k noFixed d,?_⟩
  rcases d with ⟨⟨⟨side,r⟩,q⟩,i⟩
  cases side <;> fin_cases q <;>
    simp [bandPoint,CyclicBandFold.rel,lower,upper]

end
end FourColor.CappedBand
