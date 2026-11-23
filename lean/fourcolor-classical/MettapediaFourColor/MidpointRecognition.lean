import MettapediaFourColor.MidpointCoarseSphere

/-!
# Midpoint marking is determined by the actual opposite-spoke relation

A degree-five vertex must be a corner. From that seed, crossing a
six-star to its opposite corner determines the complete marking. This
proves uniqueness and reduces recognition to checking a geometrically
determined set of vertices.
-/
namespace FourColor.MidpointSubdivision

open SimpleGraph Equiv.Perm Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (rotation : Data G)

def oppositeStep (v w : V) : Prop :=
  ∃ d : G.Dart, d.fst = v ∧ G.degree d.snd = 6 ∧
    ((rotation.vertexRotation ^ (3 : ℕ)) d.symm).snd = w

variable {marks : V → Prop} (P : Pattern rotation marks)
  (sphere : SphericalSixStarSupply.Sphere G rotation)

omit [DecidableEq V] in
include P in
theorem marked_of_five (v : V) (five : G.degree v = 5) : marks v := by
  by_contra outside
  have six := P.midpoint_six v outside
  omega

include P sphere in
theorem marks_iff (start v : V) (five : G.degree start = 5) :
    marks v ↔ Relation.ReflTransGen (oppositeStep rotation) start v := by
  have atStart : marks start := marked_of_five rotation P start five
  constructor
  · intro member
    obtain ⟨root⟩ := dart_exists rotation P sphere
    let R := coarse rotation P sphere root
    let H := rotationPrimalGraph R
    have step {a b : Vertex marks} (edge : H.Adj a b) :
        oppositeStep rotation a.val b.val := by
      obtain ⟨d,first,second⟩ := edge
      change Dart (G := G) marks at d
      have startPoint : d.val.fst = a.val := congrArg Subtype.val first
      have endPoint : ((rotation.vertexRotation ^ (3 : ℕ)) d.val.symm).snd = b.val :=
        congrArg Subtype.val second
      exact ⟨d.val,startPoint,near_six rotation P d,endPoint⟩
    have lift {a b : Vertex marks} (walk : H.Walk a b) :
        Relation.ReflTransGen (oppositeStep rotation) a.val b.val := by
      induction walk with
      | nil => exact .refl
      | cons edge _ ih => exact (Relation.ReflTransGen.single (step edge)).trans ih
    obtain ⟨walk⟩ := (geometry rotation P sphere root).connected ⟨start,atStart⟩ ⟨v,member⟩
    exact lift walk
  · intro reaches
    induction reaches with
    | refl => exact atStart
    | tail _ edge ih =>
      obtain ⟨d,startPoint,_,endPoint⟩ := edge
      have first : marks d.fst := startPoint.symm ▸ ih
      exact endPoint ▸ (P.opposite d first 3).mpr (Or.inr rfl)

include sphere in
theorem unique {first second : V → Prop} (A : Pattern rotation first)
    (B : Pattern rotation second) : first = second := by
  have twelve := SphericalSixStarSupply.defects_twelve G rotation sphere A.degrees
  obtain ⟨v,member⟩ := Finset.card_pos.mp (show 0 < (SixStarCounting.defects G).card by omega)
  have five : G.degree v = 5 := by
    rcases A.degrees v with h | h
    · exact h
    · simp [SixStarCounting.defects,h] at member
  funext w
  exact propext ((marks_iff rotation A sphere v w five).trans
    (marks_iff rotation B sphere v w five).symm)

end
end FourColor.MidpointSubdivision
