import MettapediaFourColor.NativeThreeStar

/-! Distinct neighbours of an actual three-valent spherical star are adjacent. -/
namespace FourColor.NativeThreeNeighbours

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)

include geometry in
theorem adjacent {v u w : V} (three : degree R v = 3)
    (first : (rotationPrimalGraph R).Adj v u)
    (second : (rotationPrimalGraph R).Adj v w) (different : u ≠ w) :
    (rotationPrimalGraph R).Adj u w := by
  obtain ⟨d,atV,atU⟩ := first
  obtain ⟨e,source,target⟩ := second
  have arity : degree R (R.vertOf d) = 3 := atV.symm ▸ three
  obtain ⟨j,same⟩ := NativeThreeStar.hub_dart R d geometry arity e (source.trans atV.symm)
  have zero : NativeThreeStar.neighbour R d 0 = u := atU
  have other : NativeThreeStar.neighbour R d j = w :=
    (congrArg (fun x => R.vertOf (R.alpha x)) same).trans target
  fin_cases j
  · exact (different (zero.symm.trans other)).elim
  · apply SimpleGraph.Adj.symm
    refine ⟨NativeThreeStar.rim R d 1,?_,?_⟩
    · exact (NativeThreeStar.rim_source R d 1).trans other
    · exact (NativeThreeStar.rim_target R d geometry arity 1).trans zero
  · refine ⟨NativeThreeStar.rim R d 0,?_,?_⟩
    · exact (NativeThreeStar.rim_source R d 0).trans zero
    · exact (NativeThreeStar.rim_target R d geometry arity 0).trans other

end
end FourColor.NativeThreeNeighbours
