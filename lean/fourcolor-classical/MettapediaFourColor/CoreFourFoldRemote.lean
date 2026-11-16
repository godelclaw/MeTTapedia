import MettapediaFourColor.CoreRemoteQuotient
import MettapediaFourColor.FourFoldFourColouring

/-!
# Remote geometry of an actual core-containing four-fold

The simple graph of the retained native map is exactly the map of the
original graph under its actual vertex label. This interpretation proves
that remote degrees and the remote-five budget survive the move. The native
map retains parallel edge occurrences; simplicity and further move supply
are not inferred from this simple-graph equality.
-/
namespace FourColor.CoreFourFoldRemote

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D)

theorem single_core (legal : LegalPair R d) :
    CoreRemoteQuotient.SingleCore (vertexLabel R d legal) (neighbour R d 0) := by
  intro u v same
  rcases equal_labels R d (congrArg Subtype.val same) with equal | ⟨hu,_⟩
  · exact Or.inl equal
  · apply Or.inr
    apply Subtype.ext
    exact ((label_eq_first_iff R d u).mpr hu).trans (label_first R d).symm

variable (geometry : Geometry R) (four : EulerianSphere.degree R ((R).vertOf d) = 4)
  (minimum : ∀ v, 4 ≤ EulerianSphere.degree R v)

theorem primal_map (legal : LegalPair R d) :
    rotationPrimalGraph (reduced R d geometry four minimum legal) =
      (rotationPrimalGraph R).map (vertexLabel R d legal) := by
  ext u v
  constructor
  · intro edge
    have different := edge.ne
    obtain ⟨x,source,target⟩ := edge
    exact ⟨different,(R).vertOf x.val,(R).vertOf ((R).alpha x.val),
      ⟨x.val,rfl,rfl⟩,source,target⟩
  · rintro ⟨different,a,b,⟨x,source,target⟩,ha,hb⟩
    have result := dart_edge_or_equal R d geometry four minimum legal x
    rw [source,target,ha,hb] at result
    exact result.resolve_left different

theorem remote_minimum (legal : LegalPair R d)
    (lower : ∀ u, u ≠ neighbour R d 0 →
      ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) u →
      5 ≤ (rotationPrimalGraph R).degree u) :
    ∀ w, w ≠ vertexLabel R d legal (neighbour R d 0) →
      ¬ (rotationPrimalGraph (reduced R d geometry four minimum legal)).Adj
        (vertexLabel R d legal (neighbour R d 0)) w →
      5 ≤ (rotationPrimalGraph (reduced R d geometry four minimum legal)).degree w := by
  exact CoreRemoteQuotient.remote_minimum (rotationPrimalGraph R) (vertexLabel R d legal)
    (neighbour R d 0) (rotationPrimalGraph (reduced R d geometry four minimum legal))
    (primal_map R d geometry four minimum legal) (single_core R d legal) (vertexLabel_surjective R d legal) lower

theorem remote_fives (legal : LegalPair R d) :
    (CoreFringeCurvature.remoteFive
      (rotationPrimalGraph (reduced R d geometry four minimum legal))
      (vertexLabel R d legal (neighbour R d 0))).card ≤
    (CoreFringeCurvature.remoteFive (rotationPrimalGraph R) (neighbour R d 0)).card := by
  exact CoreRemoteQuotient.remote_fives (rotationPrimalGraph R) (vertexLabel R d legal)
    (neighbour R d 0) (rotationPrimalGraph (reduced R d geometry four minimum legal))
    (primal_map R d geometry four minimum legal) (single_core R d legal) (vertexLabel_surjective R d legal)

end
end FourColor.CoreFourFoldRemote
