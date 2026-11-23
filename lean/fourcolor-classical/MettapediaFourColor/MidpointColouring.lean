import MettapediaFourColor.MidpointCoarseSphere
import MettapediaFourColor.SmallFiveSixBase
import MettapediaFourColor.NativeSourceReturnFrontier
import Mathlib.Data.ZMod.Basic

/-!
# Coarse colouring lifts through the recognized subdivision

The old corners receive zero. An edge midpoint receives the sum of the
two endpoint colours in the four-element vector space. All midpoint
contacts lie on middle triangles, so the two values differ by the
nonzero difference on a third coarse edge. Every smaller source field
can be lifted this way. The antiprism base independently closes the
cases with at most fourteen corners.
-/
namespace FourColor.MidpointSubdivision

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) {marks : V → Prop} (P : Pattern rotation marks)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (root : Dart (G := G) marks)

abbrev Palette := Fin 2 → ZMod 2

local notation "Gcoarse" => rotationPrimalGraph (coarse rotation P sphere root)

private theorem twice (c : Palette) : c + c = 0 := by
  funext i
  change c i + c i = 0
  rw [← two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]

private def colour (C : (Gcoarse).Coloring Palette) (v : V) : Palette :=
  if h : marks v then 0 else
    let d := (near_contact rotation P v h).choose
    C (source d) + C (source (other rotation P d))

private theorem colour_corner (C : (Gcoarse).Coloring Palette) (v : V) (marked : marks v) :
    colour rotation P sphere root C v = 0 := by rw [colour,dite_eq_left marked]

private theorem colour_midpoint (C : (Gcoarse).Coloring Palette) (d : Dart (G := G) marks) :
    colour rotation P sphere root C (near d) = C (source d) + C (source (other rotation P d)) := by
  have midpoint := near_midpoint rotation P d
  rw [colour,dite_eq_right midpoint]
  let witness := near_contact rotation P (near d) midpoint
  change C (source witness.choose) + C (source (other rotation P witness.choose)) = _
  rcases contact_cases rotation P sphere d witness.choose witness.choose_spec.symm with h | h
  · rw [← h]
  · rw [← h,other_other rotation P sphere,add_comm]

private theorem midpoint_nonzero (C : (Gcoarse).Coloring Palette) (d : Dart (G := G) marks) :
    colour rotation P sphere root C (near d) ≠ 0 := by
  rw [colour_midpoint rotation P sphere root C d]
  intro eq
  apply C.valid (coarse_edge rotation P sphere root d)
  calc
    C (source d) = C (source d) + 0 := (add_zero _).symm
    _ = C (source d) + (C (source d) + C (source (other rotation P d))) := by rw [eq]
    _ = _ := by rw [← add_assoc,twice,zero_add]

private theorem middle_proper (C : (Gcoarse).Coloring Palette) (d : Dart (G := G) marks) :
    colour rotation P sphere root C (middle rotation d).fst ≠
      colour rotation P sphere root C (middle rotation d).snd := by
  rw [middle_source rotation,middle_target rotation P sphere,
    colour_midpoint rotation P sphere root C,colour_midpoint rotation P sphere root C,
    ← next_source rotation P d,← next_source rotation P (next rotation P d)]
  intro same
  rw [add_comm (C (source d))] at same
  have equal := add_left_cancel same
  let last := next rotation P (next rotation P d)
  have edge := coarse_edge rotation P sphere root last
  rw [← next_source rotation P last] at edge
  change (Gcoarse).Adj (source last) (source (next rotation P (next rotation P
    (next rotation P d)))) at edge
  rw [next_cube rotation P sphere] at edge
  exact C.valid edge equal.symm

/-- Every complete coarse field reconstructs one field on the exact fine graph. -/
def reconstruct (C : (Gcoarse).Coloring Palette) : G.Coloring Palette :=
  .mk (colour rotation P sphere root C) (by
    intro v w edge
    by_cases first : marks v
    · let d : Dart (G := G) marks := ⟨⟨(v,w),edge⟩,first⟩
      rw [colour_corner rotation P sphere root C v first]
      exact (midpoint_nonzero rotation P sphere root C d).symm
    by_cases second : marks w
    · let d : Dart (G := G) marks := ⟨⟨(w,v),edge.symm⟩,second⟩
      rw [colour_corner rotation P sphere root C w second]
      exact midpoint_nonzero rotation P sphere root C d
    let a : G.Dart := ⟨(v,w),edge⟩
    obtain ⟨d,forward | backward⟩ := midpoint_edge rotation P sphere a first second
    · have proper := middle_proper rotation P sphere root C d
      rw [forward] at proper
      exact proper
    · have proper := middle_proper rotation P sphere root C d
      rw [backward] at proper
      exact proper.symm)

/-- Extra edges may cross the corner/midpoint partition. -/
def CompatibleEdges (marks : V → Prop) (G H : SimpleGraph V) : Prop :=
  ∀ ⦃u v⦄, H.Adj u v → G.Adj u v ∨ (marks u ∧ ¬ marks v) ∨ (¬ marks u ∧ marks v)

/-- One coarse field satisfies every retained and new edge simultaneously. -/
def reconstruct_changed (H : SimpleGraph V) (edges : CompatibleEdges marks G H)
    (C : (Gcoarse).Coloring Palette) : H.Coloring Palette :=
  .mk (colour rotation P sphere root C) (by
    have cross (u v : V) (corner : marks u) (midpoint : ¬ marks v) :
        colour rotation P sphere root C u ≠ colour rotation P sphere root C v := by
      obtain ⟨d,atMid⟩ := near_contact rotation P v midpoint
      rw [colour_corner rotation P sphere root C u corner,← atMid]
      exact (midpoint_nonzero rotation P sphere root C d).symm
    intro u v edge
    rcases edges edge with old | ⟨corner,midpoint⟩ | ⟨midpoint,corner⟩
    · exact (reconstruct rotation P sphere root C).valid old
    · exact cross u v corner midpoint
    · exact (cross v u corner midpoint).symm)

abbrev coarseGraph : SimpleGraph (Vertex marks) := (Gcoarse)

def coarseRotation : Data (Gcoarse) :=
  NativeSimpleRealization.data _ (simple rotation P sphere root)

theorem coarseSphere : SphericalSixStarSupply.Sphere (Gcoarse)
    (coarseRotation rotation P sphere root) :=
  NativeSimpleRealization.sphere _ (simple rotation P sphere root) (geometry rotation P sphere root)

theorem coarseDegrees (v : Vertex marks) : (Gcoarse).degree v = 5 ∨ (Gcoarse).degree v = 6 := by
  have equal : (Gcoarse).degree v = G.degree v.val :=
    ((Gcoarse).degree_instance_independent v _ _).trans
      ((NativeSimpleRealization.degree _ (simple rotation P sphere root) v).trans
        (coarse_degree rotation P sphere root v))
  rw [equal]
  exact P.degrees v.val

theorem strictDarts : Nat.card (Gcoarse).Dart < Nat.card G.Dart := by
  have same := Nat.card_congr (NativeSimpleRealization.dartEquiv _ (simple rotation P sphere root))
  rw [← same]
  exact strict rotation P sphere root

def lift (H : SimpleGraph V) (edges : CompatibleEdges marks G H)
    (C : (Gcoarse).Coloring (Fin 4)) : H.Coloring (Fin 4) :=
  let e : Palette ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp [Palette,ZMod.card])
  H.recolorOfEmbedding e.toEmbedding (reconstruct_changed rotation P sphere root H edges
    ((Gcoarse).recolorOfEmbedding e.symm.toEmbedding C))

omit root in
include P sphere in
theorem colourable_of_smaller (H : SimpleGraph V) (edges : CompatibleEdges marks G H)
    (smaller : NativeSourceReturnFrontier.SourceSmaller rotation.toRotationSystem) :
    H.Colorable 4 := by
  obtain ⟨root⟩ := dart_exists rotation P sphere
  let K := coarseGraph rotation P sphere root
  obtain ⟨C⟩ := smaller K (coarseRotation rotation P sphere root)
    (coarseSphere rotation P sphere root) (fun v => by
      rcases coarseDegrees rotation P sphere root v with five | six
      · exact Or.inl ((K.degree_instance_independent v _ _).trans five)
      · exact Or.inr ((K.degree_instance_independent v _ _).trans six))
    (strictDarts rotation P sphere root)
  exact ⟨lift rotation P sphere root H edges C⟩

omit root in
include P sphere in
theorem colourable_of_small (H : SimpleGraph V) (edges : CompatibleEdges marks G H)
    (small : Fintype.card (Vertex marks) ≤ 14) : H.Colorable 4 := by
  obtain ⟨root⟩ := dart_exists rotation P sphere
  obtain ⟨C⟩ := SmallFiveSixBase.colourable (coarseRotation rotation P sphere root)
    (coarseSphere rotation P sphere root) (coarseDegrees rotation P sphere root) small
  exact ⟨lift rotation P sphere root H edges C⟩

end
end FourColor.MidpointSubdivision
