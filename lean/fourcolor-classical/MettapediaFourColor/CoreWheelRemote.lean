import MettapediaFourColor.CoreRemoteQuotient
import MettapediaFourColor.JointWheelQuotient

/-!
# Actual wheel quotients preserve remote curvature

For one matched wheel the contracted cluster is the only nonsingleton
fibre. Its simple quotient therefore keeps every remote degree unchanged.
On an original five/six sphere, every remote degree is still at least five
and at most twelve remote degree-five vertices remain.
-/
namespace FourColor.CoreWheelRemote

open SimpleGraph

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (P : MatchedWheelOccurrence.Data G)

def family (_ : Unit) : MatchedWheelOccurrence.Data G := P

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem separated : JointWheelQuotient.Separated (family P) := by
  intro i j different
  exact (different (Subsingleton.elim i j)).elim

abbrev Vertex := JointWheelQuotient.Vertex (family P) (separated P)
abbrev quotient := JointWheelQuotient.quotient (family P) (separated P)
abbrev graph := JointWheelQuotient.source (family P) (separated P)

local instance : Fintype (Vertex P) := Fintype.ofFinite _
local instance : DecidableEq (Vertex P) := Classical.decEq _
local instance : DecidableRel (graph P).Adj := fun _ _ => Classical.propDecidable _

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem single_core : CoreRemoteQuotient.SingleCore (quotient P) P.hub := by
  intro u v same
  rcases (JointWheelQuotient.quotient_eq (family P) (separated P)).mp same with equal | ⟨i,hu,_⟩
  · exact Or.inl equal
  · exact Or.inr
      ((JointWheelQuotient.quotient_eq_hub_iff (family P) (separated P) i u).mpr hu)

theorem degree {u : V} (away : quotient P u ≠ quotient P P.hub)
    (remote : ¬ (graph P).Adj (quotient P P.hub) (quotient P u)) :
    (graph P).degree (quotient P u) = G.degree u :=
  CoreRemoteQuotient.degree G (quotient P) P.hub (graph P) rfl (single_core P) away remote

theorem remote_minimum
    (lower : ∀ u, u ≠ P.hub → ¬ G.Adj P.hub u → 5 ≤ G.degree u) :
    ∀ w, w ≠ quotient P P.hub → ¬ (graph P).Adj (quotient P P.hub) w →
      5 ≤ (graph P).degree w :=
  CoreRemoteQuotient.remote_minimum G (quotient P) P.hub (graph P) rfl (single_core P)
    (JointWheelQuotient.quotient_surjective (family P) (separated P)) lower

theorem remote_fives :
    (CoreFringeCurvature.remoteFive (graph P) (quotient P P.hub)).card ≤
      (CoreFringeCurvature.remoteFive G P.hub).card :=
  CoreRemoteQuotient.remote_fives G (quotient P) P.hub (graph P) rfl (single_core P)
    (JointWheelQuotient.quotient_surjective (family P) (separated P))

theorem original_sphere
    (rotation : Mettapedia.GraphTheory.FourColor.SimpleGraphDartRotation.Data G)
    (sphere : SphericalSixStarSupply.Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) :
    (∀ w, w ≠ quotient P P.hub → ¬ (graph P).Adj (quotient P P.hub) w →
      5 ≤ (graph P).degree w) ∧
    (CoreFringeCurvature.remoteFive (graph P) (quotient P P.hub)).card ≤ 12 := by
  refine ⟨remote_minimum P (fun u _ _ => by rcases degrees u with h | h <;> omega),?_⟩
  have subset : CoreFringeCurvature.remoteFive G P.hub ⊆ SixStarCounting.defects G := by
    intro v member
    have five := (Finset.mem_filter.mp member).2.2.2
    simp [SixStarCounting.defects,five]
  calc
    _ ≤ (CoreFringeCurvature.remoteFive G P.hub).card := remote_fives P
    _ ≤ (SixStarCounting.defects G).card := Finset.card_le_card subset
    _ = 12 := SphericalSixStarSupply.defects_twelve G rotation sphere degrees

end
end FourColor.CoreWheelRemote
