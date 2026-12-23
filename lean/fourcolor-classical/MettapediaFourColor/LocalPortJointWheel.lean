import MettapediaFourColor.LocalPortBypass

/-!
# Paired wheels of either parity

One pair of consecutive degree-five petals is enough to open the
striped alternative. The other petals have degree six or belong to
further disjoint pairs. The output records the change on the entire
exterior between the supplied and reconstructed colourings.
-/
namespace FourColor.Augment.Local.Port.Wheel.Native
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24MinimalFaceIntersections
open MinimalExceptionalEmbedding (graph rotation cyclic triangular triangle_facial)
open FourColor.Augment.Local.Port.Dual ExceptionalCoreOrientation ExceptionalOverlap
open EvenWheelBoundaryReading (Index)
open EvenWheelNativeRepair (Exterior exterior free attach hats)
open EvenWheelIndependentHats (petal hat petal_hat_iff)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {n : ℕ} (d : (graph D sm).Dart) (degree : (graph D sm).degree d.fst = n + 5)
  (pairs : Finset (Index n))
  (profile : ∀ i : Index n, (graph D sm).degree (petal D sm d i) =
    if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)

open PhysicalKempeBoundary
open EvenWheelNativeRepair (quotient source modelIso)
variable (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) (used : pairs.Nonempty)

include disjoint used in
theorem fill (p : Exterior D sm d (n := n) → Ink) (b : Ink)
    (fixed : ∀ v ∈ hats D sm d degree pairs profile, p v = b)
    (other : ∀ j, p (free D sm d degree pairs profile j) ≠ b) :
    ∃ q, One (exterior D sm d) p q ∧ ∃ c x, Fill (attach D sm d (n := n)) q c x := by
  obtain ⟨i,hi⟩ := used
  have keep : i-1 ∉ pairs := fun h => disjoint (i-1) h (by rwa [sub_add_cancel])
  refine repair (i := i) (EvenWheelNativeRepair.attachments D sm d degree pairs profile disjoint)
    fixed other (member D sm d degree pairs profile (i-1) keep) ?_ ?_ ?_
  · rintro s edge ⟨j,hj,e⟩
    change (graph D sm).Adj (petal D sm d i) s.val at edge
    rw [← e] at edge
    rcases (petal_hat_iff D sm d degree pairs profile i j).mp edge with h|h
    · exact (hj (h ▸ hi)).elim
    apply Subtype.ext
    rw [← e]
    exact congrArg (hat D sm d degree pairs profile) (by rw [h,add_sub_cancel_right])
  · intro j edge
    have h := (petal_hat_iff D sm d degree pairs profile j (i-1)).mp edge
    rwa [sub_add_cancel] at h
  have h := crossing D sm d degree pairs profile (i-1) keep p
  rwa [sub_add_cancel] at h

include disjoint used in
theorem reconstruct (C : (source D sm d degree pairs profile).Coloring Color) :
    ∃ full : (graph D sm).Coloring Color, One (exterior D sm d (n := n))
      (fun v => palette (C (quotient D sm d degree pairs profile v.val)))
      (fun v => palette (full v.val)) := by
  let L := hats D sm d degree pairs profile
  let P := EvenWheelJointRepair.quotient (n := n + 3) L
  let p := fun v => palette (C (P (.inl v)))
  have ok : Vertex.Proper (exterior D sm d (n := n)) p := fun {v w} edge =>
    palette.injective.ne (EvenWheelJointRepair.retained_proper _ (attach D sm d) L
      (EvenWheelNativeRepair.independent D sm d degree pairs profile) C v w edge)
  have fixed (v) (hv : v ∈ L) : p v = palette (C none) :=
    congrArg (fun y => palette (C y)) (EvenWheelJointRepair.quotient_hat _ _ hv)
  have other (i) : p (free D sm d degree pairs profile i) ≠ palette (C none) := by
    apply palette.injective.ne
    apply C.valid
    apply map_adj_apply' (show (EvenWheelJointRepair.target (exterior D sm d) (attach D sm d)).Adj
      (.inl (free D sm d degree pairs profile i)) (.inr (some i))
      from EvenWheelNativeRepair.free_attached D sm d degree pairs profile i)
    simp [EvenWheelJointRepair.quotient_outside _ _
      (EvenWheelNativeRepair.free_outside D sm d degree pairs profile i),
      EvenWheelJointRepair.quotient_core]
  obtain ⟨q,one,_,_,ready⟩ := fill D sm d degree pairs profile disjoint used p _ fixed other
  obtain ⟨C',agrees,_⟩ := install (one.proper ok) ready
  let E := modelIso D sm d degree
  let full : (graph D sm).Coloring Color := .mk (fun v => C' (E.symm v))
    (fun edge => C'.valid (E.symm.map_adj_iff.mpr edge))
  refine ⟨full,?_⟩
  have eq (v : Exterior D sm d (n := n)) : palette (full v.val) = q v := by
    change palette (C' (E.symm v.val)) = _
    rw [show E.symm v.val = Sum.inl v from E.symm_apply_apply (Sum.inl v)]
    exact agrees _
  simp only [eq,EvenWheelHatPaths.quotient_exterior]
  exact one

end
end FourColor.Augment.Local.Port.Wheel.Native
