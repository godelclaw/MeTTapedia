import MettapediaFourColor.PolygonHoleBatchBoundary

/-!
# One spherical output of a joint polygonal-hole program

Every program produces an actual native sphere with exactly its selected
centres removed. The full joint parity is accumulated on original vertex
identities. Six actual darts disappear per centre, irrespective of the
number of ears or shared boundary vertices.
-/

namespace FourColor.PolygonHoleBatch
open Mettapedia.GraphTheory.FourColor EulerianSphere PolygonHole
open GoertzelV24FaceDualConnectedness
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {V : Type u} {E : Type v}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{u, v, w} V E) {n : ℕ} (hubs : Fin n → V)

structure Output where
  Vertex : Type u
  Edge : Type v
  [vertexFinite : Fintype Vertex]
  [vertexDecidable : DecidableEq Vertex]
  [edgeFinite : Fintype Edge]
  [edgeDecidable : DecidableEq Edge]
  rotation : RotationSystem.{u, v, w} Vertex Edge
  geometry : Geometry rotation
  retained : Vertex ≃ ↥(Kept hubs)
  preserved : ∀ x y : ↥(Kept hubs), (rotationPrimalGraph R).Adj x.val y.val →
    (rotationPrimalGraph rotation).Adj (retained.symm x) (retained.symm y)
  darts : Fintype.card rotation.D + 6*n = Fintype.card R.D
  contribution : Fin n → V → ℕ
  parity : ∀ x : Vertex, degree rotation x % 2 =
    (degree R (retained x).val + ∑ i : Fin n, contribution i (retained x).val) % 2

attribute [instance] Output.vertexFinite Output.vertexDecidable
  Output.edgeFinite Output.edgeDecidable

variable {R hubs} {geometry : Geometry R}

/-- Interpretation of actual ear/fill instructions; all choices share one map. -/
def Program.output (p : Program R geometry hubs) : Output R hubs := by
  induction p with
  | @nil V E _ _ _ _ R geometry hubs =>
    exact {
      Vertex := V
      Edge := E
      rotation := R
      geometry := geometry
      retained := ⟨fun x => ⟨x,fun i => Fin.elim0 i⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
      preserved := fun _ _ edge => edge
      darts := by simp
      contribution := fun i => Fin.elim0 i
      parity := by intro x; simp }
  | @cons V E _ _ _ _ R geometry n hubs admitted first next out =>
    refine {
      Vertex := out.Vertex
      Edge := out.Edge
      rotation := out.rotation
      geometry := out.geometry
      retained := out.retained.trans (keptEquiv first admitted.injective)
      preserved := ?_
      darts := ?_
      contribution := jointContribution first out.contribution
      parity := ?_ }
    · intro x y edge
      apply out.preserved
      have retained := first.fill_preserved (x.property 0) (y.property 0) edge
      have src : FanHoleStar.vertexLabel (n := 5) first.result first.root x.val =
          (keptTail first admitted.injective x).val := by
        apply Subtype.ext
        exact FanHoleStar.label_retained first.result first.root
          (keptTail first admitted.injective x).val
      have dst : FanHoleStar.vertexLabel (n := 5) first.result first.root y.val =
          (keptTail first admitted.injective y).val := by
        apply Subtype.ext
        exact FanHoleStar.label_retained first.result first.root
          (keptTail first admitted.injective y).val
      rwa [src,dst] at retained
    · have step := first.fill_darts
      have tail := out.darts
      omega
    · intro x
      have tail := out.parity x
      have step := first.fill_parity (out.retained x).val
      have sum := joint_sum first out.contribution (out.retained x).val
      change degree out.rotation x % 2 =
        (degree R (out.retained x).val.val +
          ∑ i : Fin (n+1), jointContribution first out.contribution i (out.retained x).val.val) % 2
      omega

theorem Output.strict_darts (out : Output R hubs) (nonempty : 0 < n) :
    Fintype.card out.rotation.D < Fintype.card R.D := by
  have count := out.darts
  omega

end
end FourColor.PolygonHoleBatch
