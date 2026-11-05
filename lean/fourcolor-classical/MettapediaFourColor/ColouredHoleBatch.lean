import MettapediaFourColor.SaturatedFourthColouring
import MettapediaFourColor.PolygonHoleBatchWitness

/-!
# Joint polygon fillings selected by one saturated colouring

Each local ear and fan preserves the same complete witness. Previously
chosen holes may share rim vertices with later holes. Independence keeps
all later stars intact, so saturation and the required degrees persist.
-/
namespace FourColor.ColouredHoleBatch
open Mettapedia.GraphTheory.FourColor EulerianSphere TriangularFlip PolygonHoleBatch
open GoertzelV24FaceDualConnectedness ColouredHoleBoundary
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {V : Type u} {E : Type v}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{u,v,w} V E) (geometry : Geometry R)

/-- The local choice is consumed on the native map, retaining every colour. -/
theorem one_choice (C : (rotationPrimalGraph R).Coloring (Fin 4)) (v : V)
    (short : degree R v = 5 ∨ degree R v = 6) (simple : SimpleAt R v)
    (fourth : C v = 3) (saturated : ColouredHoleBoundary.Saturated R C v) :
    ∃ p : PolygonHole.Program R geometry v,
      ∃ D : (rotationPrimalGraph p.fill).Coloring (Fin 4), ∀ x, D x = C x.val := by
  obtain ⟨d,source⟩ := vertex_surjective R geometry v
  let P (z : V) : Prop := ∃ p : PolygonHole.Program R geometry z,
    ∃ D : (rotationPrimalGraph p.fill).Coloring (Fin 4), ∀ x, D x = C x.val
  apply Eq.mp (congrArg P source)
  have short' : degree R (R.vertOf d) = 5 ∨ degree R (R.vertOf d) = 6 := by rwa [source]
  have simple' : SimpleAt R (R.vertOf d) := by rwa [source]
  have fourth' : C (R.vertOf d) = 3 := by rwa [source]
  rcases short' with five | six
  · exact pentagon_choice R geometry C d five simple' fourth'
  · exact hexagon_choice R geometry C d six simple' fourth' (by rwa [source])

/-- No colour is reselected independently at an overlapping boundary. -/
theorem joint_choice (C : (rotationPrimalGraph R).Coloring (Fin 4))
    {n : ℕ} (hubs : Fin n → V) (admitted : Admissible R hubs)
    (short : ∀ i, degree R (hubs i) = 5 ∨ degree R (hubs i) = 6)
    (fourth : ∀ i, C (hubs i) = 3)
    (saturated : ∀ i, ColouredHoleBoundary.Saturated R C (hubs i)) :
    ∃ p : Program R geometry hubs,
      ∃ D : (rotationPrimalGraph p.output.rotation).Coloring (Fin 4),
        ∀ x, D x = C (p.output.retained x).val := by
  induction n generalizing V E with
  | zero =>
    refine ⟨.nil R geometry hubs,C,?_⟩
    intro x
    rfl
  | succ n ih =>
    obtain ⟨first,D,agree⟩ := one_choice R geometry C (hubs 0)
      (short 0) (admitted.simple 0) (fourth 0) (saturated 0)
    let rest := remaining first admitted.injective
    have restShort : ∀ i, degree first.fill (rest i) = 5 ∨ degree first.fill (rest i) = 6 := by
      intro i
      rw [first.fill_outside_degree (rest i) (admitted.independent 0 i.succ)]
      exact short i.succ
    have restFourth : ∀ i, D (rest i) = 3 := by
      intro i
      rw [agree]
      exact fourth i.succ
    have restSaturated : ∀ i, ColouredHoleBoundary.Saturated first.fill D (rest i) := by
      intro i c
      obtain ⟨x,edge,col⟩ := saturated i.succ c
      have different : x ≠ hubs 0 := by
        intro same
        rw [same,fourth 0] at col
        have equality := congrArg (fun z : Fin 4 => z.val) col
        have bound := c.isLt
        change 3 = c.val at equality
        omega
      let kept : first.Vertex := ⟨x,by change x ≠ first.result.vertOf first.root; rwa [first.root_hub]⟩
      refine ⟨kept,?_,?_⟩
      · exact (first.fill_outside_adjacent (rest i) kept (admitted.independent 0 i.succ)).mpr edge
      · rw [agree]
        exact col
    obtain ⟨next,F,kept⟩ := ih first.fill first.fill_spherical D rest
      (remaining_admissible admitted first) restShort restFourth restSaturated
    refine ⟨.cons admitted first next,F,?_⟩
    intro x
    change F (x : next.output.Vertex) = C (next.output.retained x).val.val
    rw [kept,agree]

end
end FourColor.ColouredHoleBatch
