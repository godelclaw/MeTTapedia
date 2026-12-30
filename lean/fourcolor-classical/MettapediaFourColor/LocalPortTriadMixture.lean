import MettapediaFourColor.LocalPortTriadFactor

/-!
# Exact recovery or two distinct cancellations in a common exterior
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Dual.Moment Binary.Restore
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry G)
  {H : SimpleGraph (Face D)} (read : ReadsGraph D H)
  {I : Type} [Fintype I] {F : I → Face D → Face D → Trit} {c : I → Trit}
  {f : Face D → Face D → Trit}
  {x : Face D} {z : Fin 5 → Face D} {K : I → Fin 5} {P : I → Face D → Ink}

def Collision (D : Data G) (x : Face D) (P : I → Face D → Ink) (c : I → Trit) (i : V) :=
  ∃ u v w, Meeting D i u v w ∧ u ≠ x ∧ v ≠ x ∧ w ≠ x ∧
    ∑ s, c s * spin (P s) u v w = 0

include sphere g read

theorem realise_sum (k : Ring H x z) (cyc : Blink.Cyclic H z)
    (t : ∀ s, Input H x z (K s) (P s)) (c : I → Trit) :
    Realised H (fieldSum x P c) ↔ RimTest K c ∧ Safe (holeAt H x) P c :=
  (realises sphere g read (preserves k cyc t c) (field_symm x P c)).trans (factors k cyc t c)

theorem spectrum (k : Ring H x z) (cyc : Blink.Cyclic H z)
    (t : ∀ s, Input H x z (K s) (P s)) (m : RimTest K c) :
    Realised H (fieldSum x P c) ∨ ∃ i j, i ≠ j ∧ Collision D x P c i ∧ Collision D x P c j := by
  have move (i : V) (b : ZeroAt D (fieldSum x P c) i) : Collision D x P c i := by
    obtain ⟨u,v,w,a,y⟩ := b
    obtain ⟨e,j,h⟩ := borders read a
    obtain ⟨p,q,r⟩ := core_pass k cyc t m e j h y
    exact ⟨u,v,w,a,p,q,r,(outer_read P c p q r).symm.trans y⟩
  rcases zero_pair sphere g read (fun s => (t s).sums k cyc)
      (fun s => mirrored x (P s)) c with a|⟨i,j,e,b,d⟩
  · exact .inl a
  exact .inr ⟨i,j,e,move i b,move j d⟩


end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
