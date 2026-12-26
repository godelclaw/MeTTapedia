import MettapediaFourColor.LocalPortOverlapNative

/-!
# Shared corners at the supplied contacts

Every directed contact of two pentagons has the odd-path test
and the conditional one-component reversal. When hexagons are
absent a pentagon at one end requires at least seven at the other.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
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

open Bend
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {u' : Fin 6 ↪ V} {x y k : Face D} {a : Bool} {c c' : Face D → F2}

variable {r : V → F2} {W : Finset V}




def Tested (D : Data G) (v : Fin 8 ↪ V) (z : Fin 6 → Face D) :=
  (ShortFaces.size D.toRotationSystem (z 0) ≤ 5 →
    7 ≤ ShortFaces.size D.toRotationSystem (z 3)) ∧
  (∀ h, Single G (v 4) (v 0) h → ∃ p, Reads D (v 4) (v 0) p h ∧
    Vertex.Proper (outsideGraph D v) p ∧ AtEnd D v z p)

def tested_contact (D : Data G) (m : G.Dart) :=
  ∃ (v : Fin 8 ↪ V) (b : Joined G (around D) v), v 0 = m.snd ∧ v 4 = m.fst ∧
    Tested D v (row b)

include sphere g in
theorem many (internal : CubicDualInternallySixConnected G)
    (size : 20 ≤ Fintype.card V) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r W) (none : NoSix D) :
    (∃ r', Better G r r') ∨ 47 ≤ (Finset.univ.filter (tested_contact D)).card := by
  by_cases win : ∃ r', Better G r r'
  · exact .inl win
  right
  apply (Barrier.geometry g sphere internal).trans
  apply Finset.card_le_card
  intro l hl
  obtain ⟨mem,_,a|c⟩ := Finset.mem_filter.mp hl
  · obtain ⟨_,v,x,y,b,_⟩ := a
    obtain ⟨u,f,_⟩ := b.shape g internal size
    refine Finset.mem_filter.mpr ⟨mem,v,b,x,y,fun d => ?_,fun h s => ?_⟩
    · obtain ⟨_,s⟩ := all _ _ b.top.mi
      have ne := none (row b 3)
      by_contra! less
      exact win (gain_of_tait g state (both_ends sphere g b internal size s d (by omega)))
    obtain ⟨p,rp,ok⟩ := initial sphere g s
    exact ⟨p,rp,ok,(one_end sphere g b f state ok).resolve_left win⟩
  exact (none _ c.1).elim

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
