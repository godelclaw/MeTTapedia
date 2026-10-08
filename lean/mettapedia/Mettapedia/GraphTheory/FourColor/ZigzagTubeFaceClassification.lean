import Mettapedia.GraphTheory.FourColor.SerialThreeStepSeamFaces

/-!
# Structural classification of open corridor faces

Every dart belongs either to a three-step external boundary arc or to a
literal internal hexagon. Serial gluing preserves old internal hexagons,
retains the external arcs, and closes the consumed arcs into new hexagons.
-/

namespace Mettapedia.GraphTheory.FourColor.ZigzagRing

open GoertzelV24OpenTangleComposition TwoSidedOpenTangleData
open SerialTangleSmallCutTransfer OpenTangleMarkedFace SerialTangleFaceTransfer
open TwoSidedBoundaryReindex ExactFacialCycle Fin.NatCast

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (k : ℕ) [NeZero k] {V W I J : Type}

/-- The six internal darts and every actual facial step. -/
structure HexagonReading (T : TwoSidedOpenTangleData V I (Fin k) (Fin k)) where
  dart : Fin 6 → I
  distinct : Function.Injective dart
  step : ∀ i, openPhi (asOpen T) (.inl (dart i)) = .inl (dart (i + 1))

/-- Complete dart classification, retaining its boundary or internal reading. -/
def OpenFaceShape (T : TwoSidedOpenTangleData V I (Fin k) (Fin k)) : Prop :=
  ∀ d : I ⊕ (Fin k ⊕ Fin k),
    (∃ b : Fin k ⊕ Fin k, ∃ p : Fin 3,
      d = (openPhi (asOpen T) ^ p.val) (.inr b)) ∨
    (∃ H : HexagonReading k T, ∃ p : Fin 6, d = .inl (H.dart p))

omit [NeZero k] in
def HexagonReading.left
    {T : TwoSidedOpenTangleData V I (Fin k) (Fin k)} (H : HexagonReading k T)
    (U : TwoSidedOpenTangleData W J (Fin k) (Fin k)) :
    HexagonReading k (T.serialCompose U (Equiv.refl _)) where
  dart p := .inl (.inl (H.dart p))
  distinct := Sum.inl_injective.comp (Sum.inl_injective.comp H.distinct)
  step := by
    intro p
    change openPhi _ (serialDartEquiv (.inl (.inl (H.dart p)))) =
      serialDartEquiv (.inl (.inl (H.dart (p + 1))))
    rw [serial_face_left k T U _ (by intro i; simp), H.step]

omit [NeZero k] in
def HexagonReading.right
    (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))
    {U : TwoSidedOpenTangleData W J (Fin k) (Fin k)} (H : HexagonReading k U) :
    HexagonReading k (T.serialCompose U (Equiv.refl _)) where
  dart p := .inl (.inr (H.dart p))
  distinct := Sum.inl_injective.comp (Sum.inr_injective.comp H.distinct)
  step := by
    intro p
    change openPhi _ (serialDartEquiv (.inr (.inl (H.dart p)))) =
      serialDartEquiv (.inr (.inl (H.dart (p + 1))))
    rw [serial_face_right k T U _ (by intro i; simp), H.step]

private theorem arc_middle_ne
    (f : Equiv.Perm (I ⊕ (Fin k ⊕ Fin k))) (a c : I) (b : Fin k ⊕ Fin k)
    (middle : f (.inl a) = .inl c) (finish : f (.inl c) = .inr b) : a ≠ c := by
  intro eq
  have := eq ▸ middle
  rw [finish] at this
  contradiction

def seamReading
    (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))
    (U : TwoSidedOpenTangleData W J (Fin k) (Fin k))
    (i : Fin k) (a c : J) (b d : I)
    (ha : openPhi (asOpen U) (.inr (.inl i)) = .inl a)
    (hc : openPhi (asOpen U) (.inl a) = .inl c)
    (hr : openPhi (asOpen U) (.inl c) = .inr (.inl (i + 1)))
    (hb : openPhi (asOpen T) (.inr (.inr (i + 1))) = .inl b)
    (hd : openPhi (asOpen T) (.inl b) = .inl d)
    (hs : openPhi (asOpen T) (.inl d) = .inr (.inr i)) :
    HexagonReading k (T.serialCompose U (Equiv.refl _)) where
  dart := seamCycle k i a c b d
  distinct := seamCycle_injective k i a c b d
    (arc_middle_ne k _ a c _ hc hr) (arc_middle_ne k _ b d _ hd hs)
  step := seamCycle_step k T U i a c b d ha hc hr hb hd hs

theorem serial_left_arc
    (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))
    (U : TwoSidedOpenTangleData W J (Fin k) (Fin k))
    (hT : BoundaryThree k T) (i : Fin k) (p : Fin 3) :
    (openPhi (asOpen (T.serialCompose U (Equiv.refl _))) ^ p.val)
      (.inr (.inl i)) =
        serialDartEquiv (.inl ((openPhi (asOpen T) ^ p.val) (.inr (.inl i)))) := by
  obtain ⟨a, c, ha, hc, hr⟩ := hT (.inl i)
  fin_cases p <;> simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply,
    Equiv.Perm.one_apply]
  · rfl
  · exact serial_face_left k T U (.inr (.inl i)) (by intro j; simp)
  · change openPhi (asOpen (T.serialCompose U (Equiv.refl _)))
      (openPhi (asOpen (T.serialCompose U (Equiv.refl _)))
        (serialDartEquiv (.inl (.inr (.inl i))))) =
      serialDartEquiv (.inl (openPhi (asOpen T)
        (openPhi (asOpen T) (.inr (.inl i)))))
    rw [serial_face_left k T U _ (by intro j; simp), ha,
      serial_face_left k T U _ (by intro j; simp)]

theorem serial_right_arc
    (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))
    (U : TwoSidedOpenTangleData W J (Fin k) (Fin k))
    (hU : BoundaryThree k U) (i : Fin k) (p : Fin 3) :
    (openPhi (asOpen (T.serialCompose U (Equiv.refl _))) ^ p.val)
      (.inr (.inr i)) =
        serialDartEquiv (.inr ((openPhi (asOpen U) ^ p.val) (.inr (.inr i)))) := by
  obtain ⟨a, c, ha, hc, hr⟩ := hU (.inr i)
  fin_cases p <;> simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply,
    Equiv.Perm.one_apply]
  · rfl
  · exact serial_face_right k T U (.inr (.inr i)) (by intro j; simp)
  · change openPhi (asOpen (T.serialCompose U (Equiv.refl _)))
      (openPhi (asOpen (T.serialCompose U (Equiv.refl _)))
        (serialDartEquiv (.inr (.inr (.inr i))))) =
      serialDartEquiv (.inr (openPhi (asOpen U)
        (openPhi (asOpen U) (.inr (.inr i)))))
    rw [serial_face_right k T U _ (by intro j; simp), ha,
      serial_face_right k T U _ (by intro j; simp)]

theorem serial_consumed_right_arc
    (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))
    (U : TwoSidedOpenTangleData W J (Fin k) (Fin k))
    (hT : BoundaryThree k T) (hU : BoundaryThree k U) (i : Fin k) (p : Fin 3) :
    ∃ H : HexagonReading k (T.serialCompose U (Equiv.refl _)), ∃ q : Fin 6,
      serialDartEquiv (.inl ((openPhi (asOpen T) ^ p.val) (.inr (.inr i)))) =
        (.inl (H.dart q) : SerialInterior k (I := I) (J := J) ⊕ (Fin k ⊕ Fin k)) := by
  by_cases hp : p = 0
  · subst p
    obtain ⟨a, c, ha, hc, hr⟩ := hU (.inl i)
    obtain ⟨b, d, hb, hd, hs⟩ := hT (.inr (i + 1))
    have hs' : openPhi (asOpen T) (.inl d) = .inr (.inr i) := by
      simpa [boundaryNext] using hs
    exact ⟨seamReading k T U i a c b d ha hc hr hb hd hs', 0, rfl⟩
  · obtain ⟨a, c, ha, hc, hr⟩ := hU (.inl (i - 1))
    obtain ⟨b, d, hb, hd, hs⟩ := hT (.inr i)
    have hb' : openPhi (asOpen T) (.inr (.inr ((i - 1) + 1))) = .inl b := by
      simpa using hb
    have hr' : openPhi (asOpen U) (.inl c) = .inr (.inl ((i - 1) + 1)) := hr
    let H := seamReading k T U (i - 1) a c b d ha hc hr' hb' hd hs
    fin_cases p
    · exact (hp rfl).elim
    · refine ⟨H, 4, ?_⟩
      simp [H, seamReading, seamCycle, hb, serialDartEquiv]
    · refine ⟨H, 5, ?_⟩
      simp [H, seamReading, seamCycle, pow_succ, Equiv.Perm.mul_apply, hb, hd,
        serialDartEquiv]

theorem serial_consumed_left_arc
    (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))
    (U : TwoSidedOpenTangleData W J (Fin k) (Fin k))
    (hT : BoundaryThree k T) (hU : BoundaryThree k U) (i : Fin k) (p : Fin 3) :
    ∃ H : HexagonReading k (T.serialCompose U (Equiv.refl _)), ∃ q : Fin 6,
      serialDartEquiv (.inr ((openPhi (asOpen U) ^ p.val) (.inr (.inl i)))) =
        (.inl (H.dart q) : SerialInterior k (I := I) (J := J) ⊕ (Fin k ⊕ Fin k)) := by
  by_cases hp : p = 0
  · subst p
    obtain ⟨a, c, ha, hc, hr⟩ := hU (.inl (i - 1))
    obtain ⟨b, d, hb, hd, hs⟩ := hT (.inr i)
    have hb' : openPhi (asOpen T) (.inr (.inr ((i - 1) + 1))) = .inl b := by
      simpa using hb
    refine ⟨seamReading k T U (i - 1) a c b d ha hc hr hb' hd hs, 3, ?_⟩
    simp [seamReading, seamCycle, serialDartEquiv]
  · obtain ⟨a, c, ha, hc, hr⟩ := hU (.inl i)
    obtain ⟨b, d, hb, hd, hs⟩ := hT (.inr (i + 1))
    have hs' : openPhi (asOpen T) (.inl d) = .inr (.inr i) := by
      simpa [boundaryNext] using hs
    let H := seamReading k T U i a c b d ha hc hr hb hd hs'
    fin_cases p
    · exact (hp rfl).elim
    · refine ⟨H, 1, ?_⟩
      simp [H, seamReading, seamCycle, ha, serialDartEquiv]
    · refine ⟨H, 2, ?_⟩
      simp [H, seamReading, seamCycle, pow_succ, Equiv.Perm.mul_apply, ha, hc,
        serialDartEquiv]

/-- No unclassified faces appear when genuine three-step pieces are sewn. -/
theorem serial_open_face_shape
    (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))
    (U : TwoSidedOpenTangleData W J (Fin k) (Fin k))
    (hT : BoundaryThree k T) (hU : BoundaryThree k U)
    (shapeT : OpenFaceShape k T) (shapeU : OpenFaceShape k U) :
    OpenFaceShape k (T.serialCompose U (Equiv.refl _)) := by
  intro d
  obtain ⟨x, rfl⟩ := serialDartEquiv.surjective d
  cases x with
  | inl x =>
    rcases shapeT x with ⟨b, p, rfl⟩ | ⟨H, p, rfl⟩
    · cases b with
      | inl i => exact Or.inl ⟨.inl i, p, (serial_left_arc k T U hT i p).symm⟩
      | inr i => exact Or.inr (serial_consumed_right_arc k T U hT hU i p)
    · exact Or.inr ⟨H.left k U, p, rfl⟩
  | inr x =>
    rcases shapeU x with ⟨b, p, rfl⟩ | ⟨H, p, rfl⟩
    · cases b with
      | inl i => exact Or.inr (serial_consumed_left_arc k T U hT hU i p)
      | inr i => exact Or.inl ⟨.inr i, p, (serial_right_arc k T U hU i p).symm⟩
    · exact Or.inr ⟨H.right k T, p, rfl⟩

/-- All darts of one open ring belong to its two oriented boundary arcs. -/
theorem ring_open_face_shape : OpenFaceShape k (ring k) := by
  rintro ((⟨i, _ | _⟩ | ⟨i, _ | _⟩) | (i | i))
  · exact Or.inl ⟨.inl i, 1, rfl⟩
  · exact Or.inl ⟨.inr i, 1, rfl⟩
  · exact Or.inl ⟨.inl i, 2, rfl⟩
  · refine Or.inl ⟨.inr (i + 1), 2, ?_⟩
    change Sum.inl (Sum.inr (i, true)) = Sum.inl (Sum.inr ((i + 1) - 1, true))
    simp
  · exact Or.inl ⟨.inl i, 0, rfl⟩
  · exact Or.inl ⟨.inr i, 0, rfl⟩

omit [NeZero k] in
private theorem hidden_face_shape_congr (T U : HiddenTangle (Fin k) (Fin k))
    (h : T = U) : OpenFaceShape k T.data ↔ OpenFaceShape k U.data := by
  subst U
  rfl

/-- Classification at every literal internal height, with no finite table. -/
theorem tube_open_face_shape (n : ℕ) : OpenFaceShape k (tube k n).data := by
  induction n with
  | zero => exact ring_open_face_shape k
  | succ n ih =>
    apply (hidden_face_shape_congr k _ _ (tube_succ k n)).mpr
    exact serial_open_face_shape k _ _ (tube_boundary_three k n)
      (ring_boundary_three k) ih (ring_open_face_shape k)

omit [NeZero k] in
def HexagonReading.reindex
    {T : TwoSidedOpenTangleData V I (Fin k) (Fin k)} (H : HexagonReading k T)
    (e : Equiv.Perm (Fin k ⊕ Fin k)) :
    HexagonReading k (TwoSidedBoundaryReindex.reindex T e) where
  dart := H.dart
  distinct := H.distinct
  step := by
    intro p
    apply (darts e).injective
    rw [← TwoSidedBoundaryJoint.phi_map]
    exact H.step p

omit [NeZero k] in
theorem open_face_shape_reindex
    (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))
    (e : Equiv.Perm (Fin k ⊕ Fin k)) (shape : OpenFaceShape k T) :
    OpenFaceShape k (reindex T e) := by
  have powers (n : ℕ) (d : I ⊕ (Fin k ⊕ Fin k)) :
      darts e ((openPhi (asOpen (reindex T e)) ^ n) d) =
        (openPhi (asOpen T) ^ n) (darts e d) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← TwoSidedBoundaryJoint.phi_map,
        ih, ← Equiv.Perm.mul_apply, ← pow_succ']
  intro d
  rcases shape (darts e d) with ⟨b, p, hb⟩ | ⟨H, p, hp⟩
  · refine Or.inl ⟨e.symm b, p, (darts e).injective ?_⟩
    rw [powers]
    simpa [darts] using hb
  · exact Or.inr ⟨H.reindex k e, p, (darts e).injective hp⟩

/-- Phase changes preserve complete facial classification. -/
theorem phasedTube_open_face_shape (phase : Fin k) (n : ℕ) :
    OpenFaceShape k (phasedTube k phase n) :=
  open_face_shape_reindex k _ _ (tube_open_face_shape k n)

end
end Mettapedia.GraphTheory.FourColor.ZigzagRing
