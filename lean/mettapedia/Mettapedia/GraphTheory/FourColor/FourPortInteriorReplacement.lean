import Mettapedia.GraphTheory.FourColor.FourPortCountRewire
import Mettapedia.GraphTheory.FourColor.OpenTangleClosedWitness
import Mettapedia.GraphTheory.FourColor.OpenTangleReplacementClass

/-! # A literal four-port interior exchange

The two cubic trees have different port attachments and the same ordered
face return. When the exchanged ports carry the same colour, one actual
joint witness transports while fixing the entire exterior and central edge.
The geometric consumer requires a connected exterior; disconnected cases
need a separate cut argument. The exchange has equal size and is not itself
a strict reduction or a universal boundary-support replacement.
-/

namespace Mettapedia.GraphTheory.FourColor.FourPortInteriorReplacement

open GoertzelV24OpenTangleComposition OpenTangleData
open GoertzelV24CompositeSeamCubic GoertzelV24CompositeSeamMultigraph
open GoertzelV24BoundaryEssentialGluing
open GoertzelV24TwoEdgeCutMinimality OpenTangleClosedWitness
open OpenTangleMarkedFace OpenTanglePortReplacement OpenTangleReplacementEuler
open PermutationFirstReturnRestriction GoertzelV24OrderedCutFaceReturnProfile
open GoertzelV24RetainedSpliceFaceCount FourPortCountRewire Fin.NatCast
open SerialTangleFaceTransfer SerialTangleFaceCode

abbrev Dart := Bool ⊕ Fin 4

local instance boundaryDecidable (d : Dart) : Decidable (Boundary d) := by
  cases d with
  | inl _ => exact isFalse id
  | inr _ => exact isTrue trivial

def rotateFn (h : Bool) : Dart → Dart
  | .inl false => .inr (if h then 3 else 0)
  | .inl true => .inr (if h then 1 else 2)
  | .inr p =>
      if h then
        if p = 0 then .inl false else
        if p = 1 then .inr 2 else
        if p = 2 then .inl true else .inr 0
      else
        if p = 0 then .inr 1 else
        if p = 1 then .inl false else
        if p = 2 then .inr 3 else .inl true

private theorem rotate_three : ∀ h d, rotateFn h (rotateFn h (rotateFn h d)) = d := by
  decide +kernel

def rotation (h : Bool) : Equiv.Perm Dart where
  toFun := rotateFn h
  invFun := fun d => rotateFn h (rotateFn h d)
  left_inv := rotate_three h
  right_inv := rotate_three h

def internalFlip : Equiv.Perm Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := by intro b; cases b <;> rfl
  right_inv := by intro b; cases b <;> rfl

def patch (h : Bool) : OpenTangleData Bool Bool (Fin 4) where
  interiorVert := id
  boundaryVert := portVertex h
  interiorAlpha := internalFlip
  interiorAlpha_involutive := by intro b; cases b <;> rfl
  interiorAlpha_fixfree := by intro b; cases b <;> decide
  rho := rotation h
  vert_rho := by
    have hh : ∀ h d, openTangleVertOf id (portVertex h) (rotateFn h d) =
        openTangleVertOf id (portVertex h) d := by decide +kernel
    exact hh h
  interior_no_self_loops := by intro b; cases b <;> decide
  outer := .inr 0

theorem cubic : ∀ h, OpenIsCubic (patch h) := by
  unfold OpenIsCubic openDartsAt
  decide +kernel

theorem rotation_cyclic (h : Bool) : OpenRotationCyclic (patch h) := by
  have finite : ∀ h (d e : Dart), (patch h).vertOf d = (patch h).vertOf e →
      ∃ n : Fin 3, ((patch h).rho ^ n.val) d = e := by decide +kernel
  intro d e hv
  obtain ⟨n,hn⟩ := finite h d e hv
  exact ⟨(n.val : Int), by rw [zpow_natCast]; exact hn⟩

theorem return_at (h : Bool) (b : Fin 4) : returnCode (patch h) b = b+1 := by
  have finite : ∀ h (b : Fin 4), ∃ n : Fin 3,
      0 < n.val ∧ ((openPhi (patch h)) ^ n.val) (.inr b) = .inr (b+1) ∧
      ∀ i : Fin 3, 0 < i.val → i.val < n.val →
        ¬ Boundary (((openPhi (patch h)) ^ i.val) (.inr b)) := by decide +kernel
  obtain ⟨n,hpos,hend,hbefore⟩ := finite h b
  have arc : ReturnArc (openPhi (patch h)) Boundary (.inr b) (.inr (b+1)) n.val := by
    refine ⟨hpos,hend,?_⟩
    intro i hi hin
    exact hbefore ⟨i, by omega⟩ hi hin
  have hr := nextHit_eq_of_returnArc (openPhi (patch h)) Boundary
    ⟨.inr b,trivial⟩ ⟨.inr (b+1),trivial⟩ arc
  change boundaryCoordinate Bool (Fin 4)
    (nextHitPerm (openPhi (patch h)) Boundary ⟨.inr b,trivial⟩) = b+1
  rw [hr]
  rfl

theorem same_return : returnCode (patch false) = returnCode (patch true) := by
  ext b
  rw [return_at,return_at]

def faceRelabel : Equiv.Perm Dart :=
  Equiv.swap (.inl false) (.inr 1) * Equiv.swap (.inl true) (.inr 3)

theorem face_conjugate :
    faceRelabel.permCongr (openPhi (patch false)) = openPhi (patch true) := by
  ext d
  have hh : ∀ d : Dart,
      faceRelabel.permCongr (openPhi (patch false)) d = openPhi (patch true) d := by
    decide +kernel
  exact hh d

theorem same_mass : eulerMass (patch false) = eulerMass (patch true) := by
  have hc := card_permCongr_partition_parts faceRelabel (openPhi (patch false))
  rw [face_conjugate] at hc
  simp only [eulerMass]
  omega

theorem connected (h : Bool) : (sideMultigraph (patch h)).Connected := by
  let e := sideEdgeOf (patch h) false
  have he : ((sideMultigraph (patch h)).fst e = false ∧
      (sideMultigraph (patch h)).snd e = true) ∨
      ((sideMultigraph (patch h)).fst e = true ∧
       (sideMultigraph (patch h)).snd e = false) :=
    sideMultigraph_ends (patch h) false
  intro u v
  cases u <;> cases v
  · exact .refl
  · apply Relation.ReflTransGen.single
    exact ⟨e, by simp, he⟩
  · apply Relation.ReflTransGen.single
    exact ⟨e, by simp, he.symm⟩
  · exact .refl

theorem boundary_surjective : ∀ h, Function.Surjective (patch h).boundaryVert := by
  decide +kernel

def field (w : SquareBoundaryWord) (z : Color) : Dart → Color :=
  Sum.elim (fun _ => z) w

theorem field_proper_iff (h : Bool) (w : SquareBoundaryWord) (z : Color) :
    IsColor (patch h) (field w z) ↔ IsExtension h w z := by
  cases h <;>
    simp [IsColor,field,patch,OpenTangleData.vertOf,openTangleVertOf,
      portVertex,IsExtension,ProperColorTriple,Sum.forall,Bool.forall_bool,
      Fin.forall_fin_succ] <;> aesop

/-- Joint equality at the exchanged ports preserves the same central colour. -/
theorem exchange_proper (w : SquareBoundaryWord) (z : Color)
    (old : IsExtension false w z) (same : w 1 = w 3) :
    IsExtension true w z := by
  simp only [IsExtension, Bool.false_eq_true, ite_false, ite_true] at old ⊢
  simp_all [ProperColorTriple]
  aesop

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V I B : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype B] [DecidableEq B]
  (outside : OpenTangleData V I B) (seam : B ≃ Fin 4)

/-- A connected exterior supplies the geometric induction class independently
of the transported colouring. Every exterior attachment stays literal. -/
theorem class_preserved
    (hout : (sideMultigraph outside).Connected)
    (old : BridgelessSphericalCubicMapData
      (outside.composeRotationSystem (patch false) seam)) :
    BridgelessSphericalCubicMapData
      (outside.composeRotationSystem (patch true) seam) := by
  apply OpenTangleReplacementClass.mapClass outside (patch false) (patch true) seam
    same_return same_mass (cubic true) (rotation_cyclic true) hout (connected true)
  · apply OpenTangleConnectedReplacement.essential_of_surjective
    intro v
    obtain ⟨p,hp⟩ := boundary_surjective true v
    exact ⟨seam.symm p, by simpa using hp⟩
  · exact seam.symm.injective.ne (by decide : (0 : Fin 4) ≠ 1)
  · exact old

/-- One exact joint witness carries through the literal exchange, without
changing any exterior dart, including each seam attachment. -/
theorem carry_witness (l : I ⊕ B → Color) (hl : IsColor outside l)
    (z : Color)
    (old : IsExtension false (fun p => l (.inr (seam.symm p))) z)
    (same : l (.inr (seam.symm 1)) = l (.inr (seam.symm 3))) :
    ∃ c : (outside.composeRotationSystem (patch true) seam).EdgeColoring Color,
      (outside.composeRotationSystem (patch true) seam).IsTaitEdgeColoring c ∧
      ∀ d, c ((outside.composeRotationSystem (patch true) seam).edgeOf
        (composeDartEquiv (.inl d))) = l d := by
  apply glueOpen outside (patch true) seam l
    (field (fun p => l (.inr (seam.symm p))) z) hl
  · exact (field_proper_iff true _ z).2 (exchange_proper _ z old same)
  · intro p
    simp [field]

end
end Mettapedia.GraphTheory.FourColor.FourPortInteriorReplacement
