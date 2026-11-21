import MettapediaFourColor.NativeSourceFold

/-!
# Four-folds and three-star deletions contract connected native fibres

The four-fold contracts its actual three-vertex star. Three-star deletion
contracts one spoke. All remaining fibres are singletons. These geometric
facts compose with the original source fibre interpretation.
-/
namespace FourColor.NativeSourceFoldFibres
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (legal : LegalPair R d)
local notation "q" => vertexLabel R d legal

theorem single_core : SourceConnectedFibres.SingleCore q (q (R.vertOf d)) := by
  intro u v same
  rcases equal_labels R d (congrArg Subtype.val same) with equal | both
  · exact Or.inl equal
  · apply Or.inr
    apply Subtype.ext
    change label R d u = label R d (R.vertOf d)
    rw [label_hub]
    exact (label_eq_first_iff R d u).mpr both.1

theorem core_connected :
    ((rotationPrimalGraph R).induce {v | q v = q (R.vertOf d)}).Connected := by
  let root : {v | q v = q (R.vertOf d)} := ⟨R.vertOf d,rfl⟩
  let : Nonempty {v | q v = q (R.vertOf d)} := ⟨root⟩
  have reaches (v : {v | q v = q (R.vertOf d)}) :
      ((rotationPrimalGraph R).induce {v | q v = q (R.vertOf d)}).Reachable v root := by
    have identified : Identified R d v.val := by
      have value := congrArg Subtype.val v.property
      change label R d v.val = label R d (R.vertOf d) at value
      rw [label_hub] at value
      exact (label_eq_first_iff R d v.val).mp value
    rcases identified with same | first | third
    · have same : v = root := Subtype.ext same
      rw [same]
    · apply SimpleGraph.Adj.reachable
      change (rotationPrimalGraph R).Adj v.val (R.vertOf d)
      rw [first]
      exact ⟨reverse R d 0,rfl,by simp [reverse,R.alpha_involutive,spoke_source]⟩
    · apply SimpleGraph.Adj.reachable
      change (rotationPrimalGraph R).Adj v.val (R.vertOf d)
      rw [third]
      exact ⟨reverse R d 2,rfl,by simp [reverse,R.alpha_involutive,spoke_source]⟩
  exact ⟨fun u v => (reaches u).trans (reaches v).symm⟩

theorem connected_fibres : SourceConnectedFibres.Connected (rotationPrimalGraph R) q :=
  SourceConnectedFibres.of_single_core (rotationPrimalGraph R) q (q (R.vertOf d))
    (single_core R d legal) (core_connected R d legal).preconnected

end
end FourColor.NativeSourceFoldFibres

namespace FourColor.NativeSourceThreeFibres
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3)
local notation "q" => project R d geometry three

theorem single_core : SourceConnectedFibres.SingleCore q (q (R.vertOf d)) := by
  intro u v same
  by_cases first : u = R.vertOf d
  · exact Or.inr (congrArg q first)
  · by_cases second : v = R.vertOf d
    · exact Or.inr (same.trans (congrArg q second))
    · apply Or.inl
      have value := congrArg Subtype.val same
      rwa [project_value R d geometry three u first,
        project_value R d geometry three v second] at value

theorem core_connected :
    ((rotationPrimalGraph R).induce {v | q v = q (R.vertOf d)}).Connected := by
  let root : {v | q v = q (R.vertOf d)} := ⟨R.vertOf d,rfl⟩
  let : Nonempty {v | q v = q (R.vertOf d)} := ⟨root⟩
  have reaches (v : {v | q v = q (R.vertOf d)}) :
      ((rotationPrimalGraph R).induce {v | q v = q (R.vertOf d)}).Reachable v root := by
    by_cases first : v.val = R.vertOf d
    · have same : v = root := Subtype.ext first
      rw [same]
    · have same : v.val = R.vertOf (R.alpha d) := by
        have value := congrArg Subtype.val v.property
        rwa [project_value R d geometry three v.val first,project_hub_value] at value
      apply SimpleGraph.Adj.reachable
      change (rotationPrimalGraph R).Adj v.val (R.vertOf d)
      rw [same]
      exact ⟨R.alpha d,rfl,by rw [R.alpha_involutive]⟩
  exact ⟨fun u v => (reaches u).trans (reaches v).symm⟩

theorem connected_fibres : SourceConnectedFibres.Connected (rotationPrimalGraph R) q :=
  SourceConnectedFibres.of_single_core (rotationPrimalGraph R) q (q (R.vertOf d))
    (single_core R d geometry three) (core_connected R d geometry three).preconnected

end
end FourColor.NativeSourceThreeFibres
