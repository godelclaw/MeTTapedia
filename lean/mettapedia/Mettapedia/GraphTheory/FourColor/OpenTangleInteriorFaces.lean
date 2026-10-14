import Mettapedia.GraphTheory.FourColor.OpenTanglePortReplacement

/-! # Interior face observations in an arbitrary exterior

Keep every dart of the replaced piece and only the ordered ports of
the exterior. Actual cofaciality on the piece is then computed by the
exterior's first return and the piece's complete face permutation.
This retains face lengths within the piece without bounding exterior
face lengths.
-/

namespace Mettapedia.GraphTheory.FourColor.OpenTangleInteriorFaces

open Equiv Equiv.Perm
open GoertzelV24OpenTangleComposition GoertzelV24OrderedCutFaceReturnProfile
open OpenTangleMarkedFace OpenTanglePortReplacement
open SerialTangleFaceTransfer SerialTangleFaceCode FaceReturnSum
open PermutationFirstReturnRestriction

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V W I J L R : Type*}

def Hit : Carrier I J L R → Prop := Sum.elim Boundary (fun _ => True)

theorem seam_hit (d : Carrier I J L R) (h : IsSeam d) : Hit d := by
  rcases d with (i | l) | (j | r)
  · exact h
  · trivial
  · trivial
  · trivial

def coordinate (m : L ≃ R) : {d : Carrier I J L R // Hit d} ≃ R ⊕ (J ⊕ R) :=
  Equiv.subtypeSum.trans (Equiv.sumCongr ((boundaryCoordinate I L).trans m)
    (Equiv.subtypeUnivEquiv (fun _ => trivial)))

def exchange : Perm (R ⊕ (J ⊕ R)) where
  toFun
    | .inl p => .inr (.inr p)
    | .inr (.inl d) => .inr (.inl d)
    | .inr (.inr p) => .inl p
  invFun
    | .inl p => .inr (.inr p)
    | .inr (.inl d) => .inr (.inl d)
    | .inr (.inr p) => .inl p
  left_inv := by rintro (p | (d | p)) <;> rfl
  right_inv := by rintro (p | (d | p)) <;> rfl

def chart (piece : OpenTangleData W J R) (outsideReturn : Perm R) :
    Perm (R ⊕ (J ⊕ R)) :=
  Equiv.sumCongr outsideReturn (openPhi piece) * exchange

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

theorem coordinate_return (outside : OpenTangleData V I L)
    (piece : OpenTangleData W J R) (m : L ≃ R) :
    (coordinate (I := I) (J := J) m).permCongr
        (nextHitPerm (Equiv.sumCongr (openPhi outside) (openPhi piece)) Hit) =
      Equiv.sumCongr (m.permCongr (returnCode outside)) (openPhi piece) := by
  unfold Hit
  rw [nextHitPerm_sum]
  ext x
  rcases x with p | d
  · rfl
  · change Sum.inr (nextHitPerm (openPhi piece) (fun _ => True) ⟨d, trivial⟩).val =
      Sum.inr (openPhi piece d)
    rw [nextHit_apply_of_step _ _ _ trivial]

theorem coordinate_exchange (m : L ≃ R) :
    (coordinate (I := I) (J := J) m).permCongr
      (observedSwap m Hit seam_hit) = exchange := by
  ext x
  rcases x with p | d | p
  · change (Sum.inr (Sum.inr (m (m.symm p))) : R ⊕ (J ⊕ R)) =
      Sum.inr (Sum.inr p)
    rw [m.apply_symm_apply]
  · rfl
  · change Sum.inl (m (m.symm p)) = Sum.inl p
    rw [m.apply_symm_apply]

/-- The finite chart describes literal darts of the sewn map. -/
theorem right_sameCycle (outside : OpenTangleData V I L)
    (piece : OpenTangleData W J R) (m : L ≃ R) (p : R) (d : J ⊕ R) :
    (outside.composeRotationSystem piece m).phi.SameCycle
      (composeDartEquiv (.inl (.inr (m.symm p)))) (composeDartEquiv (.inr d)) ↔
      (chart piece (m.permCongr (returnCode outside))).SameCycle (.inl p) (.inr d) := by
  let first : {d : Carrier I J L R // Hit d} := ⟨.inl (.inr (m.symm p)), trivial⟩
  let second : {d : Carrier I J L R // Hit d} := ⟨.inr d, trivial⟩
  let operation := nextHitPerm (Equiv.sumCongr (openPhi outside) (openPhi piece)) Hit *
    observedSwap m Hit seam_hit
  have computed : (coordinate (I := I) (J := J) m).permCongr operation =
      chart piece (m.permCongr (returnCode outside)) := by
    rw [Equiv.permCongr_mul, coordinate_return, coordinate_exchange]
    rfl
  have exactCycle := OpenTangleMarkedFace.compose_sameCycle_iff
    outside piece m Hit seam_hit first second
  have transported := (permCongr_sameCycle_iff
    (coordinate (I := I) (J := J) m) operation first second).symm
  rw [computed] at transported
  have first_coord : coordinate m first = .inl p := by
    change Sum.inl (m (m.symm p)) = Sum.inl p
    rw [m.apply_symm_apply]
  rw [first_coord] at transported
  exact exactCycle.trans transported

set_option backward.isDefEq.respectTransparency false in
/-- A face perimeter splits into its actual left and right dart counts.
An equivalence of carriers does not change multiplicity. -/
theorem face_card_split (outside : OpenTangleData V I L)
    (piece : OpenTangleData W J R) (m : L ≃ R) (anchor : I ⊕ L) :
    ((outside.composeRotationSystem piece m).faceOrbit
      (composeDartEquiv (.inl anchor))).card =
      (Finset.univ.filter fun d : I ⊕ L =>
        (outside.composeRotationSystem piece m).phi.SameCycle
          (composeDartEquiv (.inl anchor)) (composeDartEquiv (.inl d))).card +
      (Finset.univ.filter fun d : J ⊕ R =>
        (outside.composeRotationSystem piece m).phi.SameCycle
          (composeDartEquiv (.inl anchor)) (composeDartEquiv (.inr d))).card := by
  let RS := outside.composeRotationSystem piece m
  let onLeft := fun d : I ⊕ L => RS.phi.SameCycle
    (composeDartEquiv (.inl anchor)) (composeDartEquiv (.inl d))
  let onRight := fun d : J ⊕ R => RS.phi.SameCycle
    (composeDartEquiv (.inl anchor)) (composeDartEquiv (.inr d))
  have observation (x : Carrier I J L R) : Sum.elim onLeft onRight x ↔
      RS.phi.SameCycle (composeDartEquiv (.inl anchor)) (composeDartEquiv x) := by
    rcases x with x | x <;> rfl
  let e : {d : RS.D // RS.phi.SameCycle (composeDartEquiv (.inl anchor)) d} ≃
      {d : Carrier I J L R // Sum.elim onLeft onRight d} :=
    { toFun := fun d => ⟨composeDartEquiv.symm d.val, by
        apply (observation _).mpr
        rw [Equiv.apply_symm_apply]
        exact d.property⟩
      invFun := fun d => ⟨composeDartEquiv d.val, by
        rcases d with ⟨d | d, hd⟩ <;> exact hd⟩
      left_inv := fun d => Subtype.ext (composeDartEquiv.apply_symm_apply d.val)
      right_inv := fun d => Subtype.ext (composeDartEquiv.symm_apply_apply d.val) }
  have card := Nat.card_congr (e.trans Equiv.subtypeSum)
  rw [Nat.card_sum] at card
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, RotationSystem.faceOrbit,
    Sum.elim_inl, Sum.elim_inr, RS, onLeft, onRight] using card

end
end Mettapedia.GraphTheory.FourColor.OpenTangleInteriorFaces
