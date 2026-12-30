import MettapediaFourColor.EdgeTurnSimple

/-!
# A supply law from marked triangles even when different triples touch
-/
namespace FourColor.EdgeTurn
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarDualStructure EulerianSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (geo : Geometry R)

open SphericalTurns GoertzelV24FaceDualConnectedness

/-- Count corners inside a selected family of triangles, with the
corner represented by the dart that leaves its vertex. -/
def corners (a : R.D → Prop) (v : V) := ((R.dartsAt v).filter a).card

def Boundary (a : R.D → Prop) (d : R.D) : F2 :=
  (if a d then 1 else 0) + (if a (R.alpha d) then 1 else 0)

/-- At a corner the reversed sense costs two in the signed sum. -/
theorem corner_sum (a : R.D → Prop) (v : V) :
    (∑ d ∈ R.dartsAt v, sign (if a d then 1 else 0)) =
      (degree R v : K) - 2 * corners R a v := by
  have eq (d) : sign (if a d then 1 else 0) = 1 - (if a d then 2 else 0) := by
    split <;> decide
  simp only [eq,sum_sub_distrib,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,EulerianSphere.degree,corners]
  ring

/-- Marked and unmarked faces have opposite senses. Their actual
boundary realizes exactly the edges that change sense. -/
theorem boundary_local (a : R.D → Prop) (turn : ∀ d, a (R.phi d) ↔ a d)
    (balance : ∀ v, degree R v % 3 = 2 * corners R a v % 3) :
    Local R (Boundary R a) := by
  refine ⟨fun d => by rw [Boundary,Boundary,R.alpha_involutive,add_comm],?_⟩
  intro v
  refine ⟨fun d => if a d then 1 else 0,?_,?_⟩
  · rw [corner_sum,sub_eq_zero]
    have eq := congrArg (fun n : ℕ => (n : K)) (balance v)
    simpa [K,ZMod.natCast_mod] using eq
  · intro d _
    have same := turn (R.alpha d)
    simp only [RotationSystem.phi,Equiv.Perm.mul_apply,R.alpha_involutive] at same
    simp only [jumps,same,Boundary]

def island (U : V → Prop) (d : R.D) : Prop :=
  U (R.vertOf d) ∧ U (R.vertOf (R.phi d)) ∧ U (tip R d)

include geo in
theorem island_turn (U : V → Prop) (d : R.D) : island R U (R.phi d) ↔ island R U d := by
  simp only [island,tip,EulerianDartGeometry.triangular R geo]
  tauto

/-- The selected vertices may have edges joining different triangles.
Degrees on and off the islands can be arbitrarily large. -/
def Islands (U : V → Prop) : Prop :=
  (∀ v, U v → degree R v % 3 = 2 ∧ corners R (island R U) v = 1) ∧
  ∀ v, ¬U v → degree R v % 3 = 0

include geo
theorem islands_local {U : V → Prop} (h : Islands R U) :
    Local R (Boundary R (island R U)) := by
  apply boundary_local R _ (island_turn R geo U)
  intro v
  by_cases hv : U v
  · rw [(h.1 v hv).1,(h.1 v hv).2]
  · have z : (R.dartsAt v).filter (island R U) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro d hd
      obtain ⟨here,inside⟩ := mem_filter.mp hd
      exact hv ((mem_filter.mp here).2 ▸ inside.1)
    rw [h.2 v hv,corners,z,card_empty]

theorem islands_witness (simple : Function.Injective R.endpoints)
    {U : V → Prop} (h : Islands R U) :
    ∃ C : (rotationPrimalGraph R).Coloring Color, Displays R C (Boundary R (island R U)) :=
  paint R geo simple (islands_local R geo h)


end
end FourColor.EdgeTurn
