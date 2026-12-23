import MettapediaFourColor.LocalPortSpot

/-!
# Using both halves of a single interval

After the first exchange the same separator is available at the same
split. This permits a second slide and another exchange with the same
return gap, even if a different opposite turn would fail the test.
-/
namespace FourColor.Augment.Local.Port.Dual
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

open RimWord

variable {k : ℕ} [NeZero k] {d : Fin k → G.Dart} {a : Ink} {i j : Fin k}


namespace Cycle

abbrev twiceAt (w : Word k) (a : Ink) (i : Fin k) (P Q : Word k → Prop) :=
  a ≠ 0 ∧ Turn w a i ∧ ∀ j, Turn w a j → bit a (w i) ≠ bit a (w j) →
    ∃ t, let v := half w a i j t
         offer w v ∧ P v ∧
           (Q v ∨ ∃ l, offer v (half v a i j l) ∧ Q (half v a i j l))

include sphere in
theorem Here.twiceAt (g : Geometry G) (c : Cycle D u d) (r : Here D u m f p)
    {P Q : Word k → Prop} (yes : Cycle.twiceAt (word D d p) a i P Q) :
    ∃ q v, Here D u m f q ∧ P (word D d q) ∧ Here D u m f v ∧ Q (word D d v) := by
  obtain ⟨nz,turn,cases⟩ := yes
  have disk := Cycle.planar sphere c g
  obtain ⟨j,h,_⟩ := disk.paired (p := p) (a := a) (i := i) turn
  obtain ⟨t,pick,dest,rest⟩ := cases j (disk.turns h.symm) (disk.direction h)
  obtain ⟨q,y,eq,still⟩ := Here.half_keep sphere g c r nz h.2 pick
  rw [← eq] at dest rest
  rcases rest with done|⟨l,can,done⟩
  · exact ⟨q,q,y,dest,y,done⟩
  obtain ⟨v,z,e⟩ := Here.half_step sphere g c y nz still can
  exact ⟨q,v,y,dest,z,e.symm ▸ done⟩

end Cycle


end
end FourColor.Augment.Local.Port.Dual
