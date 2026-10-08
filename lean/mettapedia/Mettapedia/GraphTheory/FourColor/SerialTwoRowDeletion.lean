import Mettapedia.GraphTheory.FourColor.ZigzagTubePhaseReduction
import Mettapedia.GraphTheory.FourColor.OpenTangleBoundaryView

/-!
# Literal deletion of two appended corridor rows

The surviving vertices and their complete dart stars are the original
exterior and prefix tangle. Only the two appended rings are deleted.
Their exposed right seam is paired again with a one-port phase advance.
The smaller sewn map has exactly this incidence, rotation and edge pairing.
-/

namespace Mettapedia.GraphTheory.FourColor.SerialTwoRowDeletion

open GoertzelV24OpenTangleComposition TwoSidedOpenTangleData
open GoertzelV24RotationSpliceConstructor SerialTangleSmallCutTransfer
open TwoSidedBoundaryReindex ZigzagRing
open GoertzelV24OpenTangleComposition.OpenTangleData

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
set_option backward.isDefEq.respectTransparency false

section Stars
variable {A B E F : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F]

/-- A literal surviving-star reading. New edge pairings are allowed at
the deleted vertices' neighbours; every old edge with both ends retained
has its original pairing. -/
structure RetainedStars (old : RotationSystem A E) (next : RotationSystem B F) where
  vertex : B → A
  dart : next.D → old.D
  vertex_injective : Function.Injective vertex
  dart_injective : Function.Injective dart
  incidence : ∀ d, old.vertOf (dart d) = vertex (next.vertOf d)
  rotation : ∀ d, old.rho (dart d) = dart (next.rho d)
  complete : ∀ d, (∃ v, old.vertOf d = vertex v) ↔ ∃ e, dart e = d
  retained_edge : ∀ d e, old.alpha (dart d) = dart e → next.alpha d = e

variable {C G : Type} [Fintype C] [DecidableEq C] [Fintype G] [DecidableEq G]
  {old : RotationSystem A E} {middle : RotationSystem B F} {next : RotationSystem C G}

/-- Two literal deletions share the same actual intermediate map. -/
def RetainedStars.comp (first : RetainedStars old middle)
    (second : RetainedStars middle next) : RetainedStars old next where
  vertex := first.vertex ∘ second.vertex
  dart := first.dart ∘ second.dart
  vertex_injective := first.vertex_injective.comp second.vertex_injective
  dart_injective := first.dart_injective.comp second.dart_injective
  incidence := by intro d; simp only [Function.comp_apply, first.incidence, second.incidence]
  rotation := by intro d; simp only [Function.comp_apply, first.rotation, second.rotation]
  complete := by
    intro d
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨e, he⟩ := (first.complete d).mp ⟨second.vertex v, hv⟩
      have hm : middle.vertOf e = second.vertex v := first.vertex_injective
        ((first.incidence e).symm.trans ((congrArg old.vertOf he).trans hv))
      obtain ⟨f, hf⟩ := (second.complete e).mp ⟨v, hm⟩
      exact ⟨f, (congrArg first.dart hf).trans he⟩
    · rintro ⟨e, rfl⟩
      exact ⟨next.vertOf e, by
        simp only [Function.comp_apply, first.incidence, second.incidence]⟩
  retained_edge := by
    intro d e h
    exact second.retained_edge d e (first.retained_edge _ _ h)

end Stars

variable (k : ℕ) [NeZero k]

abbrev Ports := Fin k ⊕ Fin k
abbrev PrefixDart (I : Type) := I ⊕ Ports k
abbrev OneInterior (I : Type) := (I ⊕ Dart k) ⊕ Ports k
abbrev TwoInterior (I : Type) := (OneInterior k I ⊕ Dart k) ⊕ Ports k
abbrev RetainedDart (J I : Type) := (J ⊕ Ports k) ⊕ PrefixDart k I
abbrev FullDart (J I : Type) := (J ⊕ Ports k) ⊕
  ((PrefixDart k I ⊕ AllDart k) ⊕ AllDart k)

variable {V W I J : Type}

def appendTwo (T : TwoSidedOpenTangleData V I (Fin k) (Fin k)) :
    TwoSidedOpenTangleData ((V ⊕ Vtx k) ⊕ Vtx k) (TwoInterior k I) (Fin k) (Fin k) :=
  (T.serialCompose (ring k) (Equiv.refl _)).serialCompose (ring k) (Equiv.refl _)

/-- Coordinates name each original dart before serial reassociation. -/
def appendedDarts : ((PrefixDart k I ⊕ AllDart k) ⊕ AllDart k) ≃
    TwoInterior k I ⊕ Ports k :=
  (Equiv.sumCongr serialDartEquiv (Equiv.refl _)).trans serialDartEquiv

private theorem serial_rho {A B X Y L P R : Type}
    (T : TwoSidedOpenTangleData A X L P) (U : TwoSidedOpenTangleData B Y P R)
    (d : (X ⊕ (L ⊕ P)) ⊕ (Y ⊕ (P ⊕ R))) :
    (T.serialCompose U (Equiv.refl _)).rho (serialDartEquiv d) =
      serialDartEquiv ((Equiv.sumCongr T.rho U.rho) d) := by
  change serialDartEquiv ((Equiv.sumCongr T.rho U.rho)
    (serialDartEquiv.symm (serialDartEquiv d))) = _
  rw [Equiv.symm_apply_apply]

private theorem reindex_rho_symm {A X L R L' R' : Type}
    (T : TwoSidedOpenTangleData A X L R) (e : L' ⊕ R' ≃ L ⊕ R)
    (d : X ⊕ (L ⊕ R)) :
    (asOpen (reindex T e)).rho ((darts e).symm d) =
      (darts e).symm (T.rho d) := by
  change (darts e).symm (T.rho (darts e ((darts e).symm d))) = _
  rw [Equiv.apply_symm_apply]

theorem appended_rotation (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))
    (d : (PrefixDart k I ⊕ AllDart k) ⊕ AllDart k) :
    (appendTwo k T).rho (appendedDarts k d) =
      appendedDarts k ((Equiv.sumCongr (Equiv.sumCongr T.rho (ring k).rho)
        (ring k).rho) d) := by
  rcases d with (d | d) | d <;>
    simp only [appendTwo, appendedDarts, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, serial_rho]
  all_goals rfl

def prefixVertex (v : W ⊕ V) : W ⊕ ((V ⊕ Vtx k) ⊕ Vtx k) :=
  v.map id (fun x => .inl (.inl x))

omit [NeZero k] in
theorem prefixVertex_injective : Function.Injective (prefixVertex k (W := W) (V := V)) := by
  rintro (v | v) (w | w) h <;> simp only [prefixVertex, Sum.map_inl, Sum.map_inr,
    id_eq, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl] at h ⊢ <;> exact h

def retainedRaw (d : RetainedDart k J I) : FullDart k J I :=
  d.map id (fun x => .inl (.inl x))

omit [NeZero k] in
theorem retainedRaw_injective : Function.Injective (retainedRaw k (J := J) (I := I)) := by
  rintro (v | v) (w | w) h <;> simp only [retainedRaw, Sum.map_inl, Sum.map_inr,
    id_eq, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl] at h ⊢ <;> exact h

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (O : OpenTangleData W J (Ports k))
  (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))

abbrev larger (phase : Fin k) := O.composeRotationSystem
  (asOpen (reindex (appendTwo k T) (phasePorts k phase))) (Equiv.refl _)

abbrev smaller (phase : Fin k) := O.composeRotationSystem
  (asOpen (reindex T (phasePorts k (phase + 1)))) (Equiv.refl _)

def largerCoordinates (phase : Fin k) : FullDart k J I ≃ (larger k O T phase).D :=
  (Equiv.sumCongr (Equiv.refl _) ((appendedDarts k).trans
    (darts (phasePorts k phase)).symm)).trans composeDartEquiv

def smallerCoordinates (phase : Fin k) : RetainedDart k J I ≃ (smaller k O T phase).D :=
  (Equiv.sumCongr (Equiv.refl _) (darts (phasePorts k (phase + 1))).symm).trans
    composeDartEquiv

def fullVertex : FullDart k J I → W ⊕ ((V ⊕ Vtx k) ⊕ Vtx k)
  | .inl d => .inl (O.vertOf d)
  | .inr (.inl (.inl d)) => .inr (.inl (.inl (T.vertOf d)))
  | .inr (.inl (.inr d)) => .inr (.inl (.inr ((ring k).vertOf d)))
  | .inr (.inr d) => .inr (.inr ((ring k).vertOf d))

omit [DecidableEq I] in
theorem larger_incidence (phase : Fin k) (d : FullDart k J I) :
    (larger k O T phase).vertOf (largerCoordinates k O T phase d) = fullVertex k O T d := by
  change (O.composeData (asOpen (reindex (appendTwo k T) (phasePorts k phase)))
    (Equiv.refl _)).vertOf _ = _
  unfold largerCoordinates
  rw [Equiv.trans_apply]
  erw [composeData_vertOf_composeDartEquiv]
  rcases d with d | ((d | d) | d)
  · rfl
  all_goals
    simp only [Equiv.sumCongr_apply, Sum.map_inr, disjointVertOf, asOpen_vertOf,
      vert_reindex]
    simp only [appendTwo, appendedDarts, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
    erw [Equiv.apply_symm_apply]
    simp only [serialCompose_vertOf_serialDartEquiv, serialSourceVertOf, fullVertex]

theorem smaller_incidence (phase : Fin k) (d : RetainedDart k J I) :
    (smaller k O T phase).vertOf (smallerCoordinates k O T phase d) =
      OpenTangleData.disjointVertOf O (asOpen T) d := by
  change (O.composeData (asOpen (reindex T (phasePorts k (phase + 1))))
    (Equiv.refl _)).vertOf _ = _
  unfold smallerCoordinates
  rw [Equiv.trans_apply]
  erw [composeData_vertOf_composeDartEquiv]
  cases d with
  | inl d => rfl
  | inr d =>
    simp only [Equiv.sumCongr_apply, Sum.map_inr, disjointVertOf, asOpen_vertOf,
      vert_reindex, Equiv.apply_symm_apply]

def originalDart (phase : Fin k) (d : (smaller k O T phase).D) :
    (larger k O T phase).D :=
  largerCoordinates k O T phase (retainedRaw k ((smallerCoordinates k O T phase).symm d))

theorem originalDart_injective (phase : Fin k) :
    Function.Injective (originalDart k O T phase) :=
  (largerCoordinates k O T phase).injective.comp
    ((retainedRaw_injective k).comp (smallerCoordinates k O T phase).symm.injective)

/-- Every retained dart is incident with its original retained vertex. -/
theorem originalDart_incidence (phase : Fin k) (d : (smaller k O T phase).D) :
    (larger k O T phase).vertOf (originalDart k O T phase d) =
      prefixVertex k ((smaller k O T phase).vertOf d) := by
  obtain ⟨d, rfl⟩ := (smallerCoordinates k O T phase).surjective d
  simp only [originalDart, Equiv.symm_apply_apply, larger_incidence, smaller_incidence]
  cases d with
  | inl d => rfl
  | inr d => simp only [retainedRaw, Sum.map_inr, fullVertex, disjointVertOf,
      asOpen_vertOf, prefixVertex]

omit [DecidableEq I] in
theorem larger_rotation (phase : Fin k) (d : FullDart k J I) :
    (larger k O T phase).rho (largerCoordinates k O T phase d) =
      largerCoordinates k O T phase ((Equiv.sumCongr O.rho
        (Equiv.sumCongr (Equiv.sumCongr T.rho (ring k).rho) (ring k).rho)) d) := by
  change (O.composeData (asOpen (reindex (appendTwo k T) (phasePorts k phase)))
    (Equiv.refl _)).rho _ = _
  rw [composeData_rho_apply]
  unfold largerCoordinates
  simp only [Equiv.trans_apply]
  erw [Equiv.symm_apply_apply]
  cases d with
  | inl d => rfl
  | inr d =>
    apply congrArg composeDartEquiv
    simp only [Equiv.sumCongr_apply, Sum.map_inr]
    apply congrArg Sum.inr
    simp only [Equiv.trans_apply, reindex_rho_symm, appended_rotation]
    rfl

theorem smaller_rotation (phase : Fin k) (d : RetainedDart k J I) :
    (smaller k O T phase).rho (smallerCoordinates k O T phase d) =
      smallerCoordinates k O T phase ((Equiv.sumCongr O.rho T.rho) d) := by
  change (O.composeData (asOpen (reindex T (phasePorts k (phase + 1))))
    (Equiv.refl _)).rho _ = _
  rw [composeData_rho_apply]
  unfold smallerCoordinates
  simp only [Equiv.trans_apply]
  erw [Equiv.symm_apply_apply]
  cases d with
  | inl d => rfl
  | inr d =>
    apply congrArg composeDartEquiv
    simp only [Equiv.sumCongr_apply, Sum.map_inr]
    apply congrArg Sum.inr
    exact reindex_rho_symm T (phasePorts k (phase + 1)) d

/-- The entire cyclic order of every surviving original star is unchanged. -/
theorem originalDart_rotation (phase : Fin k) (d : (smaller k O T phase).D) :
    (larger k O T phase).rho (originalDart k O T phase d) =
      originalDart k O T phase ((smaller k O T phase).rho d) := by
  obtain ⟨d, rfl⟩ := (smallerCoordinates k O T phase).surjective d
  simp only [originalDart, Equiv.symm_apply_apply, smaller_rotation, larger_rotation]
  cases d <;> rfl

/-- Surviving original vertices retain every dart of their original stars. -/
theorem originalDart_complete (phase : Fin k) (d : (larger k O T phase).D) :
    (∃ v, (larger k O T phase).vertOf d = prefixVertex k v) ↔
      ∃ e, originalDart k O T phase e = d := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨d, rfl⟩ := (largerCoordinates k O T phase).surjective d
    rw [larger_incidence] at hv
    rcases d with d | ((d | d) | d)
    · refine ⟨smallerCoordinates k O T phase (.inl d), ?_⟩
      simp only [originalDart, Equiv.symm_apply_apply]
      rfl
    · refine ⟨smallerCoordinates k O T phase (.inr d), ?_⟩
      simp only [originalDart, Equiv.symm_apply_apply]
      rfl
    · cases v <;> simp [fullVertex, prefixVertex] at hv
    · cases v <;> simp [fullVertex, prefixVertex] at hv
  · rintro ⟨e, rfl⟩
    exact ⟨(smaller k O T phase).vertOf e, originalDart_incidence k O T phase e⟩

/-- The two exposed right boundaries are the only rewired surviving darts. -/
def rightSeam : RetainedDart k J I → Prop
  | .inl (.inr (.inr _)) => True
  | .inr (.inr (.inr _)) => True
  | _ => False

/-- The local operation retains all old pairings except the exposed right
ports, which are sewn together with the specified cyclic shift. -/
def seamMate (phase : Fin k) : RetainedDart k J I → RetainedDart k J I
  | .inl (.inl d) => .inl (.inl (O.interiorAlpha d))
  | .inl (.inr (.inl i)) => .inr (.inr (.inl i))
  | .inl (.inr (.inr i)) => .inr (.inr (.inr (i + (phase + 1))))
  | .inr (.inl d) => .inr (.inl (T.interiorAlpha d))
  | .inr (.inr (.inl i)) => .inl (.inr (.inl i))
  | .inr (.inr (.inr i)) => .inl (.inr (.inr (i - (phase + 1))))

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem seamMate_involutive (phase : Fin k) :
    Function.Involutive (seamMate k O T phase) := by
  rintro ((d | (i | i)) | (d | (i | i))) <;>
    simp [seamMate, O.interiorAlpha_involutive, T.interiorAlpha_involutive]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem seamMate_fixfree (phase : Fin k) (d : RetainedDart k J I) :
    seamMate k O T phase d ≠ d := by
  rcases d with (d | (i | i)) | (d | (i | i))
  · simpa only [seamMate, ne_eq, Sum.inl.injEq] using O.interiorAlpha_fixfree d
  · simp [seamMate]
  · simp [seamMate]
  · simpa only [seamMate, ne_eq, Sum.inr.injEq, Sum.inl.injEq] using T.interiorAlpha_fixfree d
  · simp [seamMate]
  · simp [seamMate]

/-- The smaller literal family realizes precisely the computed local seam. -/
theorem smaller_pairing (phase : Fin k) (d : RetainedDart k J I) :
    (smaller k O T phase).alpha (smallerCoordinates k O T phase d) =
      smallerCoordinates k O T phase (seamMate k O T phase d) := by
  change (O.composeData (asOpen (reindex T (phasePorts k (phase + 1))))
    (Equiv.refl _)).alpha _ = _
  rcases d with (d | (i | i)) | (d | (i | i))
  · rfl
  · rfl
  · change Sum.inr (Sum.inr (Sum.inr i)) =
      Sum.inr (Sum.inr (Sum.inr ((i + (phase + 1)) + -(phase + 1))))
    simp only [Sum.inr.injEq]
    abel
  · rfl
  · rfl
  · change Sum.inr (Sum.inl (Sum.inr (i + -(phase + 1)))) =
      Sum.inr (Sum.inl (Sum.inr (i - (phase + 1))))
    simp only [sub_eq_add_neg]

omit [DecidableEq I] in
/-- Every pairing with both endpoints retained is literally unchanged. -/
theorem retained_pairing (phase : Fin k) (d : RetainedDart k J I)
    (h : ¬ rightSeam k d) :
    (larger k O T phase).alpha
        (largerCoordinates k O T phase (retainedRaw k d)) =
      largerCoordinates k O T phase (retainedRaw k (seamMate k O T phase d)) := by
  rcases d with (d | (i | i)) | (d | (i | i))
  · rfl
  · rfl
  · exact (h trivial).elim
  · rfl
  · rfl
  · exact (h trivial).elim

theorem originalDart_pairing (phase : Fin k) (d : RetainedDart k J I)
    (h : ¬ rightSeam k d) :
    (larger k O T phase).alpha (originalDart k O T phase (smallerCoordinates k O T phase d)) =
      originalDart k O T phase
        ((smaller k O T phase).alpha (smallerCoordinates k O T phase d)) := by
  simp only [originalDart, smaller_pairing, Equiv.symm_apply_apply]
  exact retained_pairing k O T phase d h

omit [DecidableEq I] in
/-- An old prefix output met the first deleted row. -/
theorem prefix_right_mate (phase i : Fin k) :
    (larger k O T phase).alpha
        (largerCoordinates k O T phase (retainedRaw k (.inr (.inr (.inr i))))) =
      largerCoordinates k O T phase (.inr (.inl (.inr (.inr (.inl i))))) := rfl

omit [DecidableEq I] in
/-- An exterior right port met the second deleted row at its old phase. -/
theorem exterior_right_mate (phase i : Fin k) :
    (larger k O T phase).alpha
        (largerCoordinates k O T phase (retainedRaw k (.inl (.inr (.inr i))))) =
      largerCoordinates k O T phase (.inr (.inr (.inr (.inr (i + phase))))) := by
  change (O.composeData (asOpen (reindex (appendTwo k T) (phasePorts k phase)))
    (Equiv.refl _)).alpha _ = _
  change Sum.inr (Sum.inr (Sum.inr i)) =
    Sum.inr (Sum.inr (Sum.inr ((i + phase) + -phase)))
  simp

/-- Precisely the exposed right seam met a deleted row. -/
theorem rightSeam_mate_deleted (phase : Fin k) (d : RetainedDart k J I)
    (h : rightSeam k d) :
    ¬ ∃ e, (larger k O T phase).alpha
      (largerCoordinates k O T phase (retainedRaw k d)) = originalDart k O T phase e := by
  rcases d with (d | (i | i)) | (d | (i | i))
  · exact h.elim
  · exact h.elim
  · rintro ⟨e, he⟩
    have hv := congrArg (larger k O T phase).vertOf he
    rw [exterior_right_mate, larger_incidence, originalDart_incidence] at hv
    rcases hs : (smaller k O T phase).vertOf e with v | v <;>
      simp [fullVertex, prefixVertex, hs] at hv
  · exact h.elim
  · exact h.elim
  · rintro ⟨e, he⟩
    have hv := congrArg (larger k O T phase).vertOf he
    rw [prefix_right_mate, larger_incidence, originalDart_incidence] at hv
    rcases hs : (smaller k O T phase).vertOf e with v | v <;>
      simp [fullVertex, prefixVertex, hs] at hv

/-- The new map retains every original edge whose two endpoints survive. -/
theorem originalDart_retained_edge (phase : Fin k)
    (d e : (smaller k O T phase).D)
    (h : (larger k O T phase).alpha (originalDart k O T phase d) =
      originalDart k O T phase e) : (smaller k O T phase).alpha d = e := by
  obtain ⟨d, rfl⟩ := (smallerCoordinates k O T phase).surjective d
  have hn : ¬ rightSeam k d := by
    intro hd
    apply rightSeam_mate_deleted k O T phase d hd
    exact ⟨e, by simpa only [originalDart, Equiv.symm_apply_apply] using h⟩
  apply originalDart_injective k O T phase
  exact (originalDart_pairing k O T phase d hn).symm.trans h

/-- The smaller sewn map is the literal surviving-star local surgery. -/
def retainedStars (phase : Fin k) : RetainedStars
    (larger k O T phase) (smaller k O T phase) where
  vertex := prefixVertex k
  dart := originalDart k O T phase
  vertex_injective := prefixVertex_injective k
  dart_injective := originalDart_injective k O T phase
  incidence := originalDart_incidence k O T phase
  rotation := originalDart_rotation k O T phase
  complete := originalDart_complete k O T phase
  retained_edge := originalDart_retained_edge k O T phase

omit [NeZero k] [DecidableEq V] [DecidableEq W] in
/-- No surviving vertex is added or lost; exactly two rows are removed. -/
theorem vertex_loss :
    Fintype.card (W ⊕ ((V ⊕ Vtx k) ⊕ Vtx k)) = Fintype.card (W ⊕ V) + 4 * k := by
  simp only [Fintype.card_sum, Vtx, Fintype.card_fin]
  omega

end
end Mettapedia.GraphTheory.FourColor.SerialTwoRowDeletion
