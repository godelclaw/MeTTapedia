import MettapediaFourColor.NativeSourceNormalization
import MettapediaFourColor.NativeCoreFourFold

/-!
# An actual four-fold preserves the complete source graph image

The graph map identifies the folded hub and its chosen opposite pair.
Every old edge either contracts inside that fibre or has an actual
retained edge. Every retained dart projects to its original edge.
-/
namespace FourColor.NativeSourceFold
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (minimum : ∀ v, 3 ≤ degree R v)
  (legal : LegalPair R d)
local notation "S" => reduced R d geometry four minimum legal
local notation "q" => vertexLabel R d legal

theorem graph : (rotationPrimalGraph R).map q = rotationPrimalGraph S := by
  ext u v
  constructor
  · rintro ⟨different,x,y,⟨point,source,target⟩,atX,atY⟩
    rcases dart_edge_or_equal R d geometry four minimum legal point with same | edge
    · exact (different (by rwa [source,target,atX,atY] at same)).elim
    · rwa [source,target,atX,atY] at edge
  · intro edge
    have different := edge.ne
    obtain ⟨point,source,target⟩ := edge
    exact ⟨different,R.vertOf point.val,R.vertOf (R.alpha point.val),
      ⟨point.val,rfl,rfl⟩,source,target⟩

theorem source_graph {W : Type} (G : SimpleGraph W) (original : W → V)
    (observed : G.map original = rotationPrimalGraph R) :
    G.map (q ∘ original) = rotationPrimalGraph S := by
  rw [← SimpleGraph.map_map,observed,graph R d geometry four minimum legal]

end
end FourColor.NativeSourceFold

namespace FourColor.NativeSourceThree
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3)
local notation "S" => NativeThreeStar.reduced R d geometry three
local notation "q" => project R d geometry three

theorem retained (v : EulerianDartDeletion.Vertex R (keep R d)) : q v.val = v := by
  apply Subtype.ext
  exact project_value R d geometry three v.val
    ((retained_vertex_iff R d geometry three v.val).mp v.property)

theorem edge {u v : V} (adjacent : (rotationPrimalGraph R).Adj u v)
    (different : q u ≠ q v) : (rotationPrimalGraph S).Adj (q u) (q v) := by
  have at_hub (w : V) (adjacent : (rotationPrimalGraph R).Adj (R.vertOf d) w)
      (notSame : q (R.vertOf d) ≠ q w) :
      (rotationPrimalGraph S).Adj (q (R.vertOf d)) (q w) := by
    obtain ⟨x,source,target⟩ := adjacent
    obtain ⟨i,rfl⟩ := hub_dart R d geometry three x source
    have same : w = neighbour R d i := target.symm
    rw [same] at notSame ⊢
    by_cases first : i = 0
    · subst i
      exact (notSame (Subtype.ext (by
        rw [project_hub_value,project_value R d geometry three _ (neighbour_away R d 0)]))).elim
    · apply (induced_adjacency R d geometry three _ _).mpr
      rw [project_hub_value,project_value R d geometry three _ (neighbour_away R d i)]
      exact neighbour_adj R d geometry three 0 i (Ne.symm first)
  by_cases first : u = R.vertOf d
  · subst u
    exact at_hub v adjacent different
  · by_cases second : v = R.vertOf d
    · subst v
      exact (at_hub u adjacent.symm different.symm).symm
    · apply (induced_adjacency R d geometry three _ _).mpr
      rwa [project_value R d geometry three u first,project_value R d geometry three v second]

theorem graph : (rotationPrimalGraph R).map q = rotationPrimalGraph S := by
  ext u v
  constructor
  · rintro ⟨different,x,y,adjacent,atX,atY⟩
    have mapped := edge R d geometry three adjacent (by rwa [atX,atY])
    rwa [atX,atY] at mapped
  · intro adjacent
    have mapped := SimpleGraph.map_adj_apply' (f := q)
      ((induced_adjacency R d geometry three u v).mp adjacent)
      (by simpa only [retained] using adjacent.ne)
    simpa only [retained] using mapped

theorem source_graph {W : Type} (G : SimpleGraph W) (original : W → V)
    (observed : G.map original = rotationPrimalGraph R) :
    G.map (q ∘ original) = rotationPrimalGraph S := by
  rw [← SimpleGraph.map_map,observed,graph R d geometry three]

end
end FourColor.NativeSourceThree
