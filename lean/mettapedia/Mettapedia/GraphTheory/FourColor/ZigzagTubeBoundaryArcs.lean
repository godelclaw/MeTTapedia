import Mettapedia.GraphTheory.FourColor.ZigzagTubePhaseReduction

/-!
# Three-step boundary arcs at every literal corridor height

An exterior boundary port follows two interior darts before returning to
the next port on its oriented boundary. Serial gluing changes only the
consumed seam, so the exterior arcs remain literal three-step paths.
Induction supplies both arcs at every height; cyclic phase changes retain
the original ordered return law.
-/

namespace Mettapedia.GraphTheory.FourColor.ZigzagRing

open GoertzelV24OpenTangleComposition TwoSidedOpenTangleData
open SerialTangleSmallCutTransfer OpenTangleMarkedFace
open TwoSidedBoundaryReindex SerialTangleFaceTransfer

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (k : ℕ) [NeZero k] {V W I J : Type}

/-- The two intermediate darts are genuinely interior, not later ports. -/
def BoundaryThree (T : TwoSidedOpenTangleData V I (Fin k) (Fin k)) : Prop :=
  ∀ b : Fin k ⊕ Fin k, ∃ a c : I,
    openPhi (asOpen T) (.inr b) = .inl a ∧
      openPhi (asOpen T) (.inl a) = .inl c ∧
      openPhi (asOpen T) (.inl c) = .inr (boundaryNext k b)

omit [NeZero k] in
private theorem serial_face_left
    (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))
    (U : TwoSidedOpenTangleData W J (Fin k) (Fin k))
    (d : I ⊕ (Fin k ⊕ Fin k)) (h : ∀ i, d ≠ .inr (.inr i)) :
    openPhi (asOpen (T.serialCompose U (Equiv.refl _))) (serialDartEquiv (.inl d)) =
      serialDartEquiv (.inl (openPhi (asOpen T) d)) := by
  rw [serial_phi]
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases d with d | (i | i)
  · rfl
  · rfl
  · exact (h i rfl).elim

omit [NeZero k] in
private theorem serial_face_right
    (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))
    (U : TwoSidedOpenTangleData W J (Fin k) (Fin k))
    (d : J ⊕ (Fin k ⊕ Fin k)) (h : ∀ i, d ≠ .inr (.inl i)) :
    openPhi (asOpen (T.serialCompose U (Equiv.refl _))) (serialDartEquiv (.inr d)) =
      serialDartEquiv (.inr (openPhi (asOpen U) d)) := by
  rw [serial_phi]
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases d with d | (i | i)
  · rfl
  · exact (h i rfl).elim
  · rfl

/-- Only the middle seam is changed; the external three-step arcs survive. -/
theorem serial_boundary_three
    (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))
    (U : TwoSidedOpenTangleData W J (Fin k) (Fin k))
    (hT : BoundaryThree k T) (hU : BoundaryThree k U) :
    BoundaryThree k (T.serialCompose U (Equiv.refl _)) := by
  rintro (i | i)
  · obtain ⟨a, c, ha, hc, hr⟩ := hT (.inl i)
    refine ⟨.inl (.inl a), .inl (.inl c), ?_, ?_, ?_⟩
    · change openPhi _ (serialDartEquiv (.inl (.inr (.inl i)))) =
        serialDartEquiv (.inl (.inl a))
      rw [serial_face_left k T U _ (by intro j; simp), ha]
    · change openPhi _ (serialDartEquiv (.inl (.inl a))) =
        serialDartEquiv (.inl (.inl c))
      rw [serial_face_left k T U _ (by intro j; simp), hc]
    · change openPhi _ (serialDartEquiv (.inl (.inl c))) =
        serialDartEquiv (.inl (.inr (boundaryNext k (.inl i))))
      rw [serial_face_left k T U _ (by intro j; simp), hr]
  · obtain ⟨a, c, ha, hc, hr⟩ := hU (.inr i)
    refine ⟨.inl (.inr a), .inl (.inr c), ?_, ?_, ?_⟩
    · change openPhi _ (serialDartEquiv (.inr (.inr (.inr i)))) =
        serialDartEquiv (.inr (.inl a))
      rw [serial_face_right k T U _ (by intro j; simp), ha]
    · change openPhi _ (serialDartEquiv (.inr (.inl a))) =
        serialDartEquiv (.inr (.inl c))
      rw [serial_face_right k T U _ (by intro j; simp), hc]
    · change openPhi _ (serialDartEquiv (.inr (.inl c))) =
        serialDartEquiv (.inr (.inr (boundaryNext k (.inr i))))
      rw [serial_face_right k T U _ (by intro j; simp), hr]

theorem ring_boundary_three : BoundaryThree k (ring k) := by
  rintro (i | i)
  · refine ⟨.inl (i, false), .inr (i, false), ?_, ?_, ?_⟩ <;> rfl
  · refine ⟨.inl (i, true), .inr (i - 1, true), ?_, ?_, ?_⟩ <;> rfl

private theorem hidden_boundary_congr (T U : HiddenTangle (Fin k) (Fin k))
    (h : T = U) : BoundaryThree k T.data ↔ BoundaryThree k U.data := by
  subst U
  rfl

/-- Both ordered boundary arcs are derived at arbitrary internal height. -/
theorem tube_boundary_three (n : ℕ) : BoundaryThree k (tube k n).data := by
  induction n with
  | zero => exact ring_boundary_three k
  | succ n ih =>
    apply (hidden_boundary_congr k _ _ (tube_succ k n)).mpr
    exact serial_boundary_three k _ _ ih (ring_boundary_three k)

theorem boundary_three_reindex
    (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))
    (e : Equiv.Perm (Fin k ⊕ Fin k))
    (commute : ∀ b, e (boundaryNext k b) = boundaryNext k (e b))
    (h : BoundaryThree k T) : BoundaryThree k (reindex T e) := by
  intro b
  obtain ⟨a, c, ha, hc, hr⟩ := h (e b)
  refine ⟨a, c, ?_, ?_, ?_⟩
  all_goals apply (darts e).injective
  · rw [← TwoSidedBoundaryJoint.phi_map]
    exact ha
  · rw [← TwoSidedBoundaryJoint.phi_map]
    exact hc
  · rw [← TwoSidedBoundaryJoint.phi_map]
    simpa only [darts, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.refl_apply, commute] using hr

/-- Phase wraparound preserves the oriented three-step boundary paths. -/
theorem phasedTube_boundary_three (phase : Fin k) (n : ℕ) :
    BoundaryThree k (phasedTube k phase n) := by
  apply boundary_three_reindex k _ _ _ (tube_boundary_three k n)
  rintro (i | i)
  · rfl
  · simp [phasePorts, boundaryNext, Equiv.addRight, sub_eq_add_neg]
    abel

theorem boundary_phi_cube
    (T : TwoSidedOpenTangleData V I (Fin k) (Fin k)) (h : BoundaryThree k T)
    (b : Fin k ⊕ Fin k) :
    (openPhi (asOpen T) ^ 3) (.inr b) = .inr (boundaryNext k b) := by
  obtain ⟨a, c, ha, hc, hr⟩ := h b
  simpa only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
    ha, hc] using hr

end
end Mettapedia.GraphTheory.FourColor.ZigzagRing
