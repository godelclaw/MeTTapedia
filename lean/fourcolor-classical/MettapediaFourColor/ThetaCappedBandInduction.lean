import MettapediaFourColor.ThetaCappedBandTriangulation
import MettapediaFourColor.ThetaCappedBandExterior
import MettapediaFourColor.ThetaCappedBandRepair
import MettapediaFourColor.ThetaWheelCarrierRepair

/-!
# Native interacting reductions and a closed constructive annular class

Every full end supplies its coupled-rim occurrence. Its actual carrier
is planar and strictly smaller, its normalized simple quotient is the
next cap state, and that state again has all native geometric guards.
Both cap states and annular length are described by incidences rather
than by successful colouring or reduction histories.

The constructive induction closes this explicit annular class. It does
not assert supply of such a decomposition in every triangulation or
remove any classical configuration certificate.
-/

namespace FourColor.ThetaCappedBand

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

set_option backward.isDefEq.respectTransparency false

noncomputable section

theorem left_native (right : Bool) (n : ℕ) :
    Hypermap.PlanarBridgelessPlainPrecubic
      (QuotientDartGeometry.carrier (rotation true right n) (triangular true right n)
        (leftOccurrence right n).quotient).dual ∧
    Nat.card {d : (graph true right n).Dart //
      QuotientDartGeometry.keep (leftOccurrence right n).quotient d} <
        Nat.card (graph true right n).Dart :=
  ThetaWheelCarrierRepair.smaller_admissible (rotation true right n) (triangular true right n)
    (sphere true right n) (leftOccurrence right n) (left_exterior_connected right n)

theorem right_native (left : Bool) (n : ℕ) :
    Hypermap.PlanarBridgelessPlainPrecubic
      (QuotientDartGeometry.carrier (rotation left true n) (triangular left true n)
        (rightOccurrence left n).quotient).dual ∧
    Nat.card {d : (graph left true n).Dart //
      QuotientDartGeometry.keep (rightOccurrence left n).quotient d} <
        Nat.card (graph left true n).Dart :=
  ThetaWheelCarrierRepair.smaller_admissible (rotation left true n) (triangular left true n)
    (sphere left true n) (rightOccurrence left n) (right_exterior_connected left n)

/-- Parallel edges in the carrier are explicitly normalized by the
simple quotient isomorphism. Its actual simple-dart loss is uniform. -/
theorem left_dart_decrease (right : Bool) (n : ℕ) :
    Nat.card (graph true right n).Dart = Nat.card (graph false right n).Dart + 114 := by
  have before := dart_balance true right n
  have after := dart_balance false right n
  have vertices := cap_contract_count right n
  omega

theorem right_dart_decrease (left : Bool) (n : ℕ) :
    Nat.card (graph left true n).Dart = Nat.card (graph left false n).Dart + 114 := by
  have before := dart_balance left true n
  have after := dart_balance left false n
  have vertices : Fintype.card (Vertex left true n) = Fintype.card (Vertex left false n) + 19 := by
    simp [vertex_count,capSize]
    omega
  omega

theorem left_native_reconstruction (right : Bool) (n : ℕ)
    (k : {d : (graph true right n).Dart //
      QuotientDartGeometry.keep (leftOccurrence right n).quotient d} → Color)
    (proper : (QuotientDartGeometry.carrier (rotation true right n) (triangular true right n)
      (leftOccurrence right n).quotient).GraphColoring k) :
    ∃ C : (graph false right n).Coloring Color, ∃ full : (graph true right n).Coloring Color,
      (∀ d, C (leftProject right n d.val.fst) = k d) ∧
      (∀ v, v ∉ (leftOccurrence right n).active → full v = C (leftProject right n v)) := by
  obtain ⟨source,full,aligned,fixed⟩ := ThetaWheelCarrierRepair.reconstruct
    (rotation true right n) (triangular true right n) (sphere true right n)
    (leftOccurrence right n) (left_exterior_connected right n) k proper
  let C := source.comp (leftQuotientIso right n).symm.toHom
  have observed (v : Vertex true right n) : C (leftProject right n v) =
      source ((leftOccurrence right n).quotient v) := by
    change source ((leftQuotientIso right n).symm (leftProject right n v)) = _
    rw [← left_quotient_observation right n v]
    simp only [RelIso.symm_apply_apply]
  exact ⟨C,full,fun d => (observed d.val.fst).trans (aligned d),
    fun v outside => (fixed v outside).trans (observed v).symm⟩

theorem right_native_reconstruction (left : Bool) (n : ℕ)
    (k : {d : (graph left true n).Dart //
      QuotientDartGeometry.keep (rightOccurrence left n).quotient d} → Color)
    (proper : (QuotientDartGeometry.carrier (rotation left true n) (triangular left true n)
      (rightOccurrence left n).quotient).GraphColoring k) :
    ∃ C : (graph left false n).Coloring Color, ∃ full : (graph left true n).Coloring Color,
      (∀ d, C (rightProject left n d.val.fst) = k d) ∧
      (∀ v, v ∉ (rightOccurrence left n).active → full v = C (rightProject left n v)) := by
  obtain ⟨source,full,aligned,fixed⟩ := ThetaWheelCarrierRepair.reconstruct
    (rotation left true n) (triangular left true n) (sphere left true n)
    (rightOccurrence left n) (right_exterior_connected left n) k proper
  let C := source.comp (rightQuotientIso left n).symm.toHom
  have observed (v : Vertex left true n) : C (rightProject left n v) =
      source ((rightOccurrence left n).quotient v) := by
    change source ((rightQuotientIso left n).symm (rightProject left n v)) = _
    rw [← right_quotient_observation left n v]
    simp only [RelIso.symm_apply_apply]
  exact ⟨C,full,fun d => (observed d.val.fst).trans (aligned d),
    fun v outside => (fixed v outside).trans (observed v).symm⟩

/-- A closed constructive induction on the independently specified
four-state geometric class, with unbounded actual graph size. -/
theorem closed_induction (left right : Bool) (n : ℕ) :
    SphericalSixStarSupply.Sphere (graph left right n) (rotation left right n) ∧
      Nonempty ((graph left right n).Coloring Color) :=
  ⟨sphere left right n,colourable left right n⟩

/-- Both steps use actual spherical graphs and actual quotient guards.
The second operation is supplied after the first, at every length. -/
theorem two_native_steps (n : ℕ) :
    Hypermap.PlanarBridgelessPlainPrecubic
      (QuotientDartGeometry.carrier (rotation true true n) (triangular true true n)
        (leftOccurrence true n).quotient).dual ∧
    Hypermap.PlanarBridgelessPlainPrecubic
      (QuotientDartGeometry.carrier (rotation false true n) (triangular false true n)
        (rightOccurrence false n).quotient).dual ∧
    Nat.card (graph true true n).Dart = Nat.card (graph false false n).Dart + 228 := by
  exact ⟨(left_native true n).1,(right_native false n).1,by
    rw [left_dart_decrease,right_dart_decrease]⟩

def jointProject (n : ℕ) : Vertex true true n → Vertex false false n :=
  rightProject false n ∘ leftProject true n

theorem projections_commute (n : ℕ) (v : Vertex true true n) :
    jointProject n v = leftProject false n (rightProject true n v) := by
  rcases v with (v | v) | row <;> rfl

/-- The two cap operations also define one exact simple quotient.
The same final graph is obtained in either order. -/
theorem joint_map (n : ℕ) : (graph true true n).map (jointProject n) = graph false false n := by
  rw [jointProject,← SimpleGraph.map_map,left_map,right_map]

theorem left_row_inactive (right : Bool) (n : ℕ) (row : Row n × Column) :
    (.inr row : Vertex true right n) ∉ (leftOccurrence right n).active := by
  rintro ⟨i,same⟩
  change Sum.inl (Sum.inl (capOccurrence.petal i)) = Sum.inr row at same
  cases same

theorem right_row_inactive (left : Bool) (n : ℕ) (row : Row n × Column) :
    (.inr row : Vertex left true n) ∉ (rightOccurrence left n).active := by
  rintro ⟨i,same⟩
  change Sum.inl (Sum.inr (capOccurrence.petal i)) = Sum.inr row at same
  cases same

/-- The entire unbounded annulus retains the supplied final field.
The two cap repairs do not select independent boundary marginals. -/
theorem reconstruct_joint (n : ℕ) (C : (graph false false n).Coloring Color) :
    ∃ full : (graph true true n).Coloring Color,
      ∀ row : Row n × Column, full (.inr row) = C (.inr row) := by
  obtain ⟨middle,full,second,first⟩ := two_step n C
  refine ⟨full,?_⟩
  intro row
  exact (first (.inr row) (left_row_inactive true n row)).trans
    (second (.inr row) (right_row_inactive false n row))

/-- A concrete constructive endpoint uses the analytic whole-band base,
the exact joint quotient, actual native reductions and strict descent. -/
theorem supplied_constructive_chain (n : ℕ) :
    ∃ full : (graph true true n).Coloring Color,
      (∀ row : Row n × Column, full (.inr row) = baseColouring n (.inr row)) ∧
      SphericalSixStarSupply.Sphere (graph true true n) (rotation true true n) ∧
      SphericalSixStarSupply.Sphere (graph false true n) (rotation false true n) ∧
      SphericalSixStarSupply.Sphere (graph false false n) (rotation false false n) ∧
      (graph true true n).map (jointProject n) = graph false false n ∧
      Nat.card (graph true true n).Dart = Nat.card (graph false false n).Dart + 228 := by
  obtain ⟨full,unchanged⟩ := reconstruct_joint n (baseColouring n)
  exact ⟨full,unchanged,sphere true true n,sphere false true n,sphere false false n,
    joint_map n,(two_native_steps n).2.2⟩

end
end FourColor.ThetaCappedBand
