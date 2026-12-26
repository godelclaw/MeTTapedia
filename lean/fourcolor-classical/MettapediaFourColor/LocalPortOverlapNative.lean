import MettapediaFourColor.LocalPortOverlapChoice

/-!
# Overlap and single-component exchange on the spherical exterior

The two shared corners each lose at least two incidences when the
centres are opened. Two pentagonal end faces therefore suffice.
One pentagonal end forces either a repair or a reversal supported
on one component, with an odd-path obstruction at the far end.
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



include sphere g in
theorem from_cover (f : Figure G v index8 u' net8)
    (u : Cover (outsideGraph D v) (row b) c c') : TaitColorable G := by
  obtain ⟨q,h,d⟩ := restore (PortRing.planar sphere g (ordered sphere g b f)) u
  obtain ⟨t,_,e⟩ := (rebuild sphere g b f h).mp d
  exact colour sphere g e

include sphere g in
theorem small_end (root : k = row b 0 ∨ k = row b 3)
    (d : ShortFaces.size D.toRotationSystem k ≤ 5) : (outsideGraph D v).degree k ≤ 3 := by
  have t := double sphere g b root
  have s := budget_outside (D := D) v k
  omega

include sphere g in
theorem both_ends (internal : CubicDualInternallySixConnected G)
    (size : 20 ≤ Fintype.card V) (s : Single G (v 4) (v 0) h)
    (d : ShortFaces.size D.toRotationSystem (row b 0) ≤ 5)
    (e : ShortFaces.size D.toRotationSystem (row b 3) ≤ 5) : TaitColorable G := by
  obtain ⟨_,f,_⟩ := b.shape g internal size
  obtain ⟨p,_,hp⟩ := initial sphere g s
  obtain ⟨q,u,t⟩ := low_roots (PortRing.planar sphere g (ordered sphere g b f)) hp
    (small_end sphere g b (.inl rfl) d) (small_end sphere g b (.inr rfl) e)
  obtain ⟨w,_,c⟩ := (rebuild sphere g b f u).mp t
  exact colour sphere g c

def AtEnd (D : Data G) (v : Fin 8 ↪ V) (z : Fin 6 → Face D) (p : Face D → Ink) :=
  let H := outsideGraph D v
  TestSite H z p ∧ (ShortFaces.size D.toRotationSystem (z 0) ≤ 5 →
    6 ≤ ShortFaces.size D.toRotationSystem (z 3) ∧
    ∃ q r, Vertex.Route H p q ∧ Vertex.Proper H q ∧ q ∘ z = meet ∧
      Side H z false (low q) ∧ Bar H (part q) (z 3) (rename ∘ q) ∧
      Turnover H z q r ∧ Vertex.Proper H r ∧ r ∘ z = meet ∧ Side H z true (low r))

include sphere g in
theorem one_end (f : Figure G v index8 u' net8) (state : Narrow G r W)
    (hp : Vertex.Proper (outsideGraph D v) p) :
    (∃ r', Better G r r') ∨ AtEnd D v (row b) p := by
  by_cases win : ∃ r', Better G r r'
  · exact .inl win
  have no : Stuck (outsideGraph D v) (row b) := by
    intro q h fill
    obtain ⟨t,_,c⟩ := (rebuild sphere g b f h).mp fill
    exact win (gain_of_tait g state (colour sphere g c))
  have disk := PortRing.planar sphere g (ordered sphere g b f)
  refine .inr ⟨test_site disk no hp,fun d => ?_⟩
  have small := small_end sphere g b (.inl rfl) d
  obtain ⟨q,path,u,e,left⟩ := begin_left disk no hp
  obtain ⟨l,s⟩ := relabel u e
  have t := limits disk no s l
  have bar := (blocked disk no s l).resolve_left fun x =>
    (show ¬ 4 ≤ 3 by decide) ((t.1 x).trans small)
  obtain ⟨k,step⟩ := immediate disk no u e left small
  refine ⟨?_,q,k,path,u,e,left,bar,step⟩
  · have far : 4 ≤ (outsideGraph D v).degree (row b 3) := t.2 bar
    have low := double sphere g b (.inr rfl)
    have upper := budget_outside (D := D) v (row b 3)
    omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
