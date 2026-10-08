import Mettapedia.GraphTheory.FourColor.ZigzagTubeTwistReduction

/-!
# Successive corridor shortening with an accumulated attachment phase

The right port at coordinate `i` attaches to the tube port `i + phase`.
Removing two rows increases this phase by one. The law holds at every
height and phase, including wraparound, and lifts every smaller colouring.

The closed consumers use one fixed actual exterior and matching. They
derive the second smaller map from the first, preserve the bridgeless
spherical cubic induction class, and retain the same exterior colours
through a common intermediate colouring. Geometric recognition of these
literal tubes and preservation of short face lengths are separate tasks.
-/

namespace Mettapedia.GraphTheory.FourColor.ZigzagRing

open GoertzelV24OpenTangleComposition SerialTangleSmallCutTransfer
open TwoSidedBoundaryReindex GoertzelV24TwoEdgeCutMinimality
open GoertzelV24CompositeSeamCubic GoertzelV24CompositeSeamMultigraph
open OpenTangleVertexReflection OpenTanglePortReplacement
open OpenTangleReplacementEuler OpenTangleRewireFaces
open Fin.NatCast

noncomputable section
attribute [local instance] Classical.propDecidable tubeVertexFintype tubeInteriorFintype
set_option backward.isDefEq.respectTransparency false

variable (k : ℕ) [NeZero k]

def phasePorts (phase : Fin k) : Equiv.Perm (Fin k ⊕ Fin k) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.addRight phase)

def phasedTube (phase : Fin k) (n : ℕ) :
    TwoSidedOpenTangleData (tube k n).V (tube k n).I (Fin k) (Fin k) :=
  reindex (tube k n).data (phasePorts k phase)

theorem phasePorts_zero : phasePorts k 0 = Equiv.refl _ := by
  ext b
  rcases b with i | i <;> simp [phasePorts, Equiv.addRight]

theorem phasedTube_zero (n : ℕ) : phasedTube k 0 n = (tube k n).data := by
  simp [phasedTube, phasePorts_zero, reindex, split, asOpen,
    OpenTangleData.reindexBoundary, OpenTangleData.boundaryReindexDartEquiv]

/-- Both boundary words refer to the same actual colouring witness. -/
theorem phasedTube_accepts (phase : Fin k) (n : ℕ) (x y : Fin k → Color) :
    (phasedTube k phase n).AcceptsBoundaryWords x (rotate k y phase) ↔
      (tube k n).Accepts x y := by
  have h := accepts_reindex (tube k n).data (phasePorts k phase) (Sum.elim x y)
  have he : Sum.elim x y ∘ phasePorts k phase = Sum.elim x (rotate k y phase) := by
    funext b
    cases b <;> rfl
  rw [he, TwoSidedBoundaryReindex.accepts_iff,
    TwoSidedBoundaryReindex.accepts_iff] at h
  exact h

/-- The phase advances when two rows are deleted; the exterior word stays fixed. -/
theorem phasedTube_reconstruct (phase : Fin k) (n : ℕ) (x y : Fin k → Color)
    (h : (phasedTube k (phase + 1) n).AcceptsBoundaryWords x y) :
    (phasedTube k phase (n + 2)).AcceptsBoundaryWords x y := by
  let z : Fin k → Color := fun i => y (i - (phase + 1))
  have hz : rotate k z (phase + 1) = y := by
    funext i
    simp [rotate, z]
  have hshift : rotate k (shift k z) phase = y := by
    funext i
    simp [rotate, shift, z, add_assoc]
  have base := (phasedTube_accepts k (phase + 1) n x z).mp (hz ▸ h)
  have enlarged := (phasedTube_accepts k phase (n + 2) x (shift k z)).mpr
    (tube_insert_two k n base)
  rwa [hshift] at enlarged

/-- Any finite number of shortenings retains the joint boundary relation. -/
theorem phasedTube_reconstruct_many (phase : Fin k) (n r : ℕ) (x y : Fin k → Color)
    (h : (phasedTube k (phase + (r : Fin k)) n).AcceptsBoundaryWords x y) :
    (phasedTube k phase (n + 2 * r)).AcceptsBoundaryWords x y := by
  induction r generalizing phase with
  | zero => simpa using h
  | succ r ih =>
    have hs : (phasedTube k ((phase + 1) + (r : Fin k)) n).AcceptsBoundaryWords x y := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using h
    have step := phasedTube_reconstruct k phase (n + 2 * r) x y (ih (phase + 1) hs)
    have length : n + 2 * r.succ = (n + 2 * r) + 2 := by omega
    rw [length]
    exact step

/-- Cyclic shifts commute with both oriented boundary-face returns. -/
theorem phasedTube_returnCode (phase : Fin k) (n : ℕ) :
    returnCode (asOpen (phasedTube k phase n)) = boundaryPerm k := by
  rw [returnCode_asOpen, phasedTube, TwoSidedBoundaryJoint.face_reindex, tube_face_code]
  ext b
  rcases b with i | i <;>
    simp [phasePorts, boundaryPerm, boundaryNext, Equiv.addRight, sub_eq_add_neg]
  abel

theorem phasedTube_mass (phase : Fin k) (n : ℕ) :
    eulerMass (asOpen (phasedTube k phase n)) = eulerMass (asOpen (tube k n).data) :=
  TwoSidedBoundaryJoint.mass_reindex _ _

section Context
variable {V I B : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype B] [DecidableEq B]
  (outside : OpenTangleData V I B) (m : B ≃ Fin k ⊕ Fin k)

abbrev phaseClosed (phase : Fin k) (n : ℕ) :=
  outside.composeRotationSystem (asOpen (phasedTube k phase n)) m

/-- Geometry survives arbitrary changes of height and cyclic phase. -/
theorem phaseClosed_class (hk : 2 ≤ k) (p q : Fin k) (r s : ℕ)
    (h : BridgelessSphericalCubicMapData (phaseClosed k outside m p r)) :
    BridgelessSphericalCubicMapData (phaseClosed k outside m q s) := by
  have structural := OpenTangleInternalReplacement.replacement_structural outside
    (asOpen (phasedTube k p r)) (asOpen (phasedTube k q s)) m m
    (by simpa only [phasedTube, TwoSidedBoundaryJoint.side_reindex] using
      tube_connected_bridgeless k hk r)
    (by simpa only [phasedTube, TwoSidedBoundaryJoint.side_reindex] using
      tube_connected_bridgeless k hk s)
  have heuler : compositeEuler outside (asOpen (phasedTube k p r)) m =
      compositeEuler outside (asOpen (phasedTube k q s)) m := by
    apply (euler_eq_iff_mass _ _
      ((phasedTube_returnCode k p r).trans (phasedTube_returnCode k q s).symm)
      outside m).mpr
    rw [phasedTube_mass, phasedTube_mass]
    exact (tube_eulerMass k r).trans (tube_eulerMass k s).symm
  exact {
    spherical := {
      cubic := isCubic_composeRotationSystem outside (asOpen (phasedTube k q s)) m
        (exterior_isCubic outside _ m h.spherical.cubic)
        (cubic_reindex _ _ (tube_isCubic k s))
      euler := by
        change compositeEuler outside (asOpen (phasedTube k q s)) m = 2
        rw [← heuler]
        exact h.spherical.euler }
    primalConnected := (structural.mp ⟨h.primalConnected, h.edgeBridgeFree⟩).1
    vertexRotationCyclic := vertexRotationCyclic_composeRotationSystem outside
      (asOpen (phasedTube k q s)) m
      (exterior_rotationCyclic outside _ m h.vertexRotationCyclic)
      (rotationCyclic_reindex _ _ (tube_rotationCyclic k s))
    edgeBridgeFree := (structural.mp ⟨h.primalConnected, h.edgeBridgeFree⟩).2 }

/-- Every smaller colouring supplies an actual original colouring. -/
theorem phaseClosed_reconstruct (phase : Fin k) (n : ℕ)
    (c : (phaseClosed k outside m (phase + 1) n).EdgeColoring Color)
    (hc : (phaseClosed k outside m (phase + 1) n).IsTaitEdgeColoring c) :
    ∃ old : (phaseClosed k outside m phase (n + 2)).EdgeColoring Color,
      (phaseClosed k outside m phase (n + 2)).IsTaitEdgeColoring old ∧
      ∀ d, old ((phaseClosed k outside m phase (n + 2)).edgeOf
          (composeDartEquiv (.inl d))) =
        c ((phaseClosed k outside m (phase + 1) n).edgeOf
          (composeDartEquiv (.inl d))) :=
  OpenTangleClosedWitness.replace outside (phasedTube k (phase + 1) n) m
    (phasedTube k phase (n + 2)) (phasedTube_reconstruct k phase n) c hc

/-- The intermediate colouring is shared by the two actual reconstructions. -/
theorem phaseClosed_reconstruct_twice (phase : Fin k) (n : ℕ)
    (c : (phaseClosed k outside m ((phase + 1) + 1) n).EdgeColoring Color)
    (hc : (phaseClosed k outside m ((phase + 1) + 1) n).IsTaitEdgeColoring c) :
    ∃ middle : (phaseClosed k outside m (phase + 1) (n + 2)).EdgeColoring Color,
      ∃ old : (phaseClosed k outside m phase ((n + 2) + 2)).EdgeColoring Color,
      (phaseClosed k outside m (phase + 1) (n + 2)).IsTaitEdgeColoring middle ∧
      (phaseClosed k outside m phase ((n + 2) + 2)).IsTaitEdgeColoring old ∧
      (∀ d, middle ((phaseClosed k outside m (phase + 1) (n + 2)).edgeOf
          (composeDartEquiv (.inl d))) =
        c ((phaseClosed k outside m ((phase + 1) + 1) n).edgeOf
          (composeDartEquiv (.inl d)))) ∧
      (∀ d, old ((phaseClosed k outside m phase ((n + 2) + 2)).edgeOf
          (composeDartEquiv (.inl d))) =
        middle ((phaseClosed k outside m (phase + 1) (n + 2)).edgeOf
          (composeDartEquiv (.inl d)))) := by
  obtain ⟨middle, hm, hmc⟩ := phaseClosed_reconstruct k outside m (phase + 1) n c hc
  obtain ⟨old, ho, hoc⟩ := phaseClosed_reconstruct k outside m phase (n + 2) middle hm
  exact ⟨middle, old, hm, ho, hmc, hoc⟩

/-- All exterior colours remain fixed over an arbitrarily long finite history. -/
theorem phaseClosed_reconstruct_many (phase : Fin k) (n r : ℕ)
    (c : (phaseClosed k outside m (phase + (r : Fin k)) n).EdgeColoring Color)
    (hc : (phaseClosed k outside m (phase + (r : Fin k)) n).IsTaitEdgeColoring c) :
    ∃ old : (phaseClosed k outside m phase (n + 2 * r)).EdgeColoring Color,
      (phaseClosed k outside m phase (n + 2 * r)).IsTaitEdgeColoring old ∧
      ∀ d, old ((phaseClosed k outside m phase (n + 2 * r)).edgeOf
          (composeDartEquiv (.inl d))) =
        c ((phaseClosed k outside m (phase + (r : Fin k)) n).edgeOf
          (composeDartEquiv (.inl d))) :=
  OpenTangleClosedWitness.replace outside (phasedTube k (phase + (r : Fin k)) n) m
    (phasedTube k phase (n + 2 * r)) (phasedTube_reconstruct_many k phase n r) c hc

omit [DecidableEq V] in
theorem phaseClosed_vertex_loss (n r : ℕ) :
    Fintype.card (V ⊕ (tube k (n + 2 * r)).V) =
      Fintype.card (V ⊕ (tube k n).V) + 4 * k * r := by
  rw [Fintype.card_sum, Fintype.card_sum]
  simp only [← Nat.card_eq_fintype_card, tube_vertex_card]
  ring

/-- Both class inputs for the second step are derived from the original. -/
theorem phaseClosed_reduce_twice (hk : 2 ≤ k) (phase : Fin k) (n : ℕ)
    (h : BridgelessSphericalCubicMapData
      (phaseClosed k outside m phase ((n + 2) + 2))) :
    BridgelessSphericalCubicMapData (phaseClosed k outside m (phase + 1) (n + 2)) ∧
      BridgelessSphericalCubicMapData (phaseClosed k outside m ((phase + 1) + 1) n) ∧
      Fintype.card (V ⊕ (tube k n).V) < Fintype.card (V ⊕ (tube k (n + 2)).V) ∧
      Fintype.card (V ⊕ (tube k (n + 2)).V) <
        Fintype.card (V ⊕ (tube k ((n + 2) + 2)).V) := by
  have middle := phaseClosed_class k outside m hk phase (phase + 1) _ (n + 2) h
  have final := phaseClosed_class k outside m hk (phase + 1) ((phase + 1) + 1) _ n middle
  refine ⟨middle, final, ?_, ?_⟩
  · have hv := twistedTube_vertex_loss k (V := V) n
    omega
  · have hv := twistedTube_vertex_loss k (V := V) (n + 2)
    omega

end Context
end
end Mettapedia.GraphTheory.FourColor.ZigzagRing
