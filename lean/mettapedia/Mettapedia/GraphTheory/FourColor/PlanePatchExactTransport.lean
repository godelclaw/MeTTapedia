import Mettapedia.GraphTheory.FourColor.PlanePatchCurvature
import Mettapedia.GraphTheory.FourColor.RotationSystemExactTransport

/-! # Exact transport of plane patches with degree-two boundaries

Vertex and dart equivalences commuting with reversal, rotation and the
outer flag preserve the actual plane patch, including boundary degrees.
This does not assume that either retained map is cubic.
-/

namespace Mettapedia.GraphTheory.FourColor.PlanePatchExactTransport

open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open PlanePatchCurvature

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E W F : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (S : RotationSystem V E) (T : RotationSystem W F)
    (d : S.D ≃ T.D) (v : V ≃ W)
    (ha : ∀ x, d (S.alpha x) = T.alpha (d x))
    (hv : ∀ x, v (S.vertOf x) = T.vertOf (d x))
    (hr : ∀ x, d (S.rho x) = T.rho (d x))
    (ho : d S.outer = T.outer)

include ha hr ho in
theorem outer_darts (a : S.D) : a ∈ outerDarts S ↔ d a ∈ outerDarts T := by
  change a ∈ orbitFaceDarts S (dartOrbitFace S S.outer) ↔
    d a ∈ orbitFaceDarts T (dartOrbitFace T T.outer)
  rw [mem_orbitFaceDarts_iff, mem_orbitFaceDarts_iff, ← ho]
  exact ⟨fun h => Quotient.sound ((RotationSystemExactTransport.sameFace_iff S T d ha hr a S.outer).mp
      (Quotient.exact h)),
    fun h => Quotient.sound ((RotationSystemExactTransport.sameFace_iff S T d ha hr a S.outer).mpr
      (Quotient.exact h))⟩

include d hv ha hr ho in
theorem boundary_vertices (x : V) : x ∈ boundaryVertices S ↔ v x ∈ boundaryVertices T := by
  constructor
  · intro member
    obtain ⟨a, outer, based⟩ := Finset.mem_image.mp member
    exact Finset.mem_image.mpr ⟨d a, (outer_darts S T d ha hr ho a).mp outer,
      (hv a).symm.trans (congrArg v based)⟩
  · intro member
    obtain ⟨b, outer, based⟩ := Finset.mem_image.mp member
    obtain ⟨a, rfl⟩ := d.surjective b
    exact Finset.mem_image.mpr ⟨a, (outer_darts S T d ha hr ho a).mpr outer,
      v.injective ((hv a).trans based)⟩

include d hv in
theorem degree_card (x : V) : (S.dartsAt x).card = (T.dartsAt (v x)).card := by
  have marks (a : S.D) : a ∈ S.dartsAt x ↔ d a ∈ T.dartsAt (v x) := by
    simp only [RotationSystem.dartsAt, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hv]
    exact ⟨fun h => congrArg v h, fun h => v.injective h⟩
  have count := Fintype.card_congr (d.subtypeEquiv
    (p := fun a => a ∈ S.dartsAt x) (q := fun b => b ∈ T.dartsAt (v x)) marks)
  simpa only [Fintype.card_coe] using count

include d hv in
theorem degree_two_card : (degreeTwo S).card = (degreeTwo T).card := by
  have marks (x : V) : x ∈ degreeTwo S ↔ v x ∈ degreeTwo T := by
    simp only [degreeTwo, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← degree_card S T d v hv x]
  have count := Fintype.card_congr (v.subtypeEquiv
    (p := fun x => x ∈ degreeTwo S) (q := fun y => y ∈ degreeTwo T) marks)
  simpa only [Fintype.card_coe] using count

include d v ha hv hr ho in
/-- All geometric hypotheses are transported by the same exact maps. -/
theorem patch (h : Patch S) : Patch T where
  connected := (RotationSystemExactTransport.primalIso S T d v ha hv).connected_iff.mp h.connected
  rotationCyclic := RotationSystemExactTransport.rotationCyclic S T d v hv hr h.rotationCyclic
  euler := by
    have edges : Fintype.card E = Fintype.card F := by
      have darts := Fintype.card_congr d
      rw [S.card_darts_eq_twice_card_edges, T.card_darts_eq_twice_card_edges] at darts
      omega
    rw [← Fintype.card_congr v, ← edges,
      ← Fintype.card_congr (RotationSystemExactTransport.faceEquiv S T d ha hr)]
    exact h.euler
  outer_simple := by
    intro a haOuter b hbOuter equal
    obtain ⟨a, rfl⟩ := d.surjective a
    obtain ⟨b, rfl⟩ := d.surjective b
    apply congrArg d
    apply h.outer_simple ((outer_darts S T d ha hr ho a).mpr haOuter)
      ((outer_darts S T d ha hr ho b).mpr hbOuter)
    exact v.injective ((hv a).trans (equal.trans (hv b).symm))
  boundary_degree := by
    intro y member
    obtain ⟨x, rfl⟩ := v.surjective y
    rw [← degree_card S T d v hv x]
    exact h.boundary_degree x ((boundary_vertices S T d v ha hv hr ho x).mpr member)
  interior_degree := by
    intro y outside
    obtain ⟨x, rfl⟩ := v.surjective y
    rw [← degree_card S T d v hv x]
    exact h.interior_degree x (fun member =>
      outside ((boundary_vertices S T d v ha hv hr ho x).mp member))

end
end Mettapedia.GraphTheory.FourColor.PlanePatchExactTransport
