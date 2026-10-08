import Mettapedia.GraphTheory.FourColor.SerialThreeStepSeamFaces
import Mettapedia.GraphTheory.FourColor.CappedCorridorRawCut

/-!
# Literal seam hexagons remain faces after cap sewing

An internal six-cycle never visits a port. Reindexing the boundary and
sewing the caps therefore preserve all its actual facial steps and exact
length. This consumes the structural three-step seam theorem.
-/

namespace Mettapedia.GraphTheory.FourColor.ZigzagRing

open GoertzelV24OpenTangleComposition SerialTangleSmallCutTransfer
open OpenTangleMarkedFace TwoSidedBoundaryReindex
open Fin.NatCast

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (k : ℕ) [NeZero k] {V I : Type}

omit [NeZero k] in
/-- Boundary phase changes fix every dart of an internal six-cycle. -/
theorem InteriorSix.reindex
    {T : TwoSidedOpenTangleData V I (Fin k) (Fin k)} {root : I}
    (h : InteriorSix k T root) (e : Equiv.Perm (Fin k ⊕ Fin k)) :
    InteriorSix k (reindex T e) root := by
  have powers (n : ℕ) :
      darts e ((openPhi (asOpen (TwoSidedBoundaryReindex.reindex T e)) ^ n) (.inl root)) =
        (openPhi (asOpen T) ^ n) (.inl root) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← TwoSidedBoundaryJoint.phi_map,
        ih, ← Equiv.Perm.mul_apply, ← pow_succ']
  refine ⟨?_, ?_, ?_⟩
  · apply (darts e).injective
    rw [powers, h.period]
    rfl
  · intro x y eq
    apply h.distinct
    simpa only [powers] using congrArg (darts e) eq
  · intro x
    obtain ⟨d, hd⟩ := h.interior x
    refine ⟨d, (darts e).injective ?_⟩
    rw [powers]
    exact hd

end
end Mettapedia.GraphTheory.FourColor.ZigzagRing

namespace Mettapedia.GraphTheory.FourColor.CappedCorridor

open GoertzelV24OpenTangleComposition SerialTangleSmallCutTransfer
open OpenTangleMarkedFace ZigzagRing ExactFacialCycle

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
set_option backward.isDefEq.respectTransparency false
variable (k : ℕ) [NeZero k] (hk : 2 ≤ k)
section Literal
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- Every step of an interior cycle is the same step in the closed map. -/
theorem literal_interior_six
    (T : TwoSidedOpenTangleData V I (Fin k) (Fin k)) (root : I)
    (h : InteriorSix k T root) :
    ((literalClosed k hk T).faceOrbit
      (composeDartEquiv (.inr (.inl root)))).card = 6 := by
  let embed : I ⊕ (Fin k ⊕ Fin k) → (literalClosed k hk T).D :=
    fun d => composeDartEquiv (.inr d)
  have step (d : I) :
      (literalClosed k hk T).phi (embed (.inl d)) =
        embed (openPhi (asOpen T) (.inl d)) := rfl
  have embed_injective : Function.Injective embed :=
    composeDartEquiv.injective.comp Sum.inr_injective
  have powers (n : ℕ) (hn : n ≤ 6) :
      ((literalClosed k hk T).phi ^ n) (embed (.inl root)) =
        embed ((openPhi (asOpen T) ^ n) (.inl root)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨d, hd⟩ := h.interior ⟨n, by omega⟩
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hd, step,
        ← hd, ← Equiv.Perm.mul_apply, ← pow_succ']
  apply card_of_period_distinct _ _ (by omega)
  · rw [powers 6 (by omega), h.period]
  · intro x y eq
    apply h.distinct
    apply embed_injective
    change ((literalClosed k hk T).phi ^ x.val) (embed (.inl root)) =
      ((literalClosed k hk T).phi ^ y.val) (embed (.inl root)) at eq
    rwa [powers x.val (by omega), powers y.val (by omega)] at eq

variable {W J : Type} [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]

/-- The new seam is an actual six-dart face of the capped ambient map. -/
theorem literal_serial_seam_face
    (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))
    (U : TwoSidedOpenTangleData W J (Fin k) (Fin k))
    (hT : BoundaryThree k T) (hU : BoundaryThree k U) (i : Fin k) :
    ((literalClosed k hk (T.serialCompose U (Equiv.refl _))).faceOrbit
      (composeDartEquiv (.inr (.inl (.inr (.inl i)))))).card = 6 :=
  literal_interior_six k hk _ _ (serial_seam_six k T U hT hU i)

/-- The same exact seam face survives any cyclic attachment phase. -/
theorem literal_phased_serial_seam_face
    (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))
    (U : TwoSidedOpenTangleData W J (Fin k) (Fin k))
    (hT : BoundaryThree k T) (hU : BoundaryThree k U) (phase i : Fin k) :
    ((literalClosed k hk (TwoSidedBoundaryReindex.reindex
      (T.serialCompose U (Equiv.refl _)) (phasePorts k phase))).faceOrbit
      (composeDartEquiv (.inr (.inl (.inr (.inl i)))))).card = 6 :=
  literal_interior_six k hk _ _
    ((serial_seam_six k T U hT hU i).reindex k (phasePorts k phase))

end Literal

omit [NeZero k] in
private theorem hidden_six_congr (T U : HiddenTangle (Fin k) (Fin k))
    (eq : T = U) :
    (∃ d : T.I, InteriorSix k T.data d) ↔
      (∃ d : U.I, InteriorSix k U.data d) := by
  subst U
  rfl

/-- Every appended literal ring supplies an internal six-cycle. -/
theorem tube_internal_six (n : ℕ) :
    ∃ d : (tube k (n + 1)).I, InteriorSix k (tube k (n + 1)).data d := by
  apply (hidden_six_congr k _ _ (tube_succ k n)).mpr
  exact ⟨.inr (.inl 0), serial_seam_six k (tube k n).data (ring k)
    (tube_boundary_three k n) (ring_boundary_three k) 0⟩

attribute [local instance] tubeVertexFintype tubeInteriorFintype

/-- A genuine hexagonal face in the same actual family used by shortening. -/
theorem map_internal_face (phase : Fin k) (n : ℕ) :
    ∃ d : (tube k (n + 1)).I,
      ((map k hk phase (n + 1)).faceOrbit
        (composeDartEquiv (.inr (.inl d)))).card = 6 := by
  obtain ⟨d, hd⟩ := tube_internal_six k n
  exact ⟨d, literal_interior_six k hk (phasedTube k phase (n + 1)) d
    (hd.reindex k (phasePorts k phase))⟩

end
end Mettapedia.GraphTheory.FourColor.CappedCorridor
