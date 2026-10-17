import Mettapedia.GraphTheory.FourColor.PortTangleKempeSewnCount

/-! # A local exchange preserves the complete exterior count observation

A local saturated selection missing every seam incidence changes no
exterior dart. Its count-cell bijection therefore retains any observed
exterior colour-pair matching, including a different pair from the move.
-/
namespace Mettapedia.GraphTheory.FourColor.PortTangleKempeLocalCount

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24HexagonPairingTargetAwareBoundary PortTangleKempeHistory
open PortTangleKempeRestriction PortTangleKempeGluing
open PortTangleKempeClassCounting PortTangleKempeSewnCount

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
universe u
variable {V W I K X J Z : Type u}
  [Fintype W] [Fintype K] [Fintype J] [Fintype Z]
  [DecidableEq W] [DecidableEq K] [DecidableEq J] [DecidableEq Z]
  (L : PortTangle V I (X ⊕ J)) (R : PortTangle W K (J ⊕ Z))
  (cubicR : IsCubic R) (moving observer : TaitColorPair)
  (localField targetLocal : Coloring L) (boundary : J ⊕ Z → Color)
  (mate : J ⊕ Z → J ⊕ Z) (selected : I ⊕ (X ⊕ J) → Prop)
  (region : KempeRegion L localField moving selected)
  (noSeam : ∀ j, ¬ selected (.inr (.inr j)))
  (local_eq : switchRegion L localField moving selected region = targetLocal)

def wholeSelection := joinedSelection selected (fun _ : K ⊕ (J ⊕ Z) => False)

include region noSeam in
theorem whole_region (c : Cell L R cubicR observer localField boundary mate) :
    KempeRegion (series L R) c.field moving (wholeSelection (K := K) (Z := Z) selected) := by
  apply region_join
  · rw [c.local_eq]
    exact region
  · exact ⟨fun _ h => h.elim,fun _ => Iff.rfl,fun _ _ _ _ _ => Iff.rfl⟩
  · intro j
    exact iff_of_false (noSeam j) id

def mapCell (c : Cell L R cubicR observer localField boundary mate) :
    Cell L R cubicR observer targetLocal boundary mate where
  field := switchRegion (series L R) c.field moving _
    (whole_region L R cubicR moving observer localField boundary mate selected region noSeam c)
  proper := switchRegion_isProper (series L R) c.field c.proper moving _
    (whole_region L R cubicR moving observer localField boundary mate selected region noSeam c)
  local_eq := by
    apply Coloring.ext'
    funext d
    have old := congrArg (fun f : Coloring L => f.color d) c.local_eq
    change c.field.color (emb₁ d) = localField.color d at old
    have target := congrArg (fun f : Coloring L => f.color d) local_eq
    change (if joinedSelection selected (fun _ : K ⊕ (J ⊕ Z) => False) (emb₁ d) then _ else _) = _
    rw [joined_emb₁,old]
    exact target
  boundary_eq := by
    have outside : restrict₂ L R (switchRegion (series L R) c.field moving _
        (whole_region L R cubicR moving observer localField boundary mate selected region noSeam c)) =
        restrict₂ L R c.field := by
      apply Coloring.ext'
      funext d
      change (if joinedSelection selected (fun _ : K ⊕ (J ⊕ Z) => False) (emb₂ d) then _ else _) = _
      simp only [joined_emb₂,ite_false]
      rfl
    exact (congrArg word outside).trans c.boundary_eq
  mate_eq := by
    have outside : restrict₂ L R (switchRegion (series L R) c.field moving _
        (whole_region L R cubicR moving observer localField boundary mate selected region noSeam c)) =
        restrict₂ L R c.field := by
      apply Coloring.ext'
      funext d
      change (if joinedSelection selected (fun _ : K ⊕ (J ⊕ Z) => False) (emb₂ d) then _ else _) = _
      simp only [joined_emb₂,ite_false]
      rfl
    have congruent (a b : Coloring R) (ha : IsProper a) (hb : IsProper b) (same : a=b) :
        physicalMate R cubicR a ha observer = physicalMate R cubicR b hb observer := by cases same;rfl
    exact (congruent _ _ _ (isProper_restrict₂ L R c.proper) outside).trans c.mate_eq

include region local_eq in
theorem target_region : KempeRegion L targetLocal moving selected := by
  rw [← local_eq]
  exact region_after L localField moving selected region

include region local_eq in
theorem reverse_local : switchRegion L targetLocal moving selected
    (target_region L moving localField targetLocal selected region local_eq) = localField := by
  subst targetLocal
  exact switch_twice L localField moving selected region

def cellEquiv : Cell L R cubicR observer localField boundary mate ≃
    Cell L R cubicR observer targetLocal boundary mate where
  toFun := mapCell L R cubicR moving observer localField targetLocal boundary mate selected region noSeam local_eq
  invFun := mapCell L R cubicR moving observer targetLocal localField boundary mate selected
    (target_region L moving localField targetLocal selected region local_eq) noSeam
    (reverse_local L moving localField targetLocal selected region local_eq)
  left_inv c := by
    apply Cell.ext
    exact switch_twice (series L R) c.field moving _
      (whole_region L R cubicR moving observer localField boundary mate selected region noSeam c)
  right_inv c := by
    apply Cell.ext
    exact switch_twice (series L R) c.field moving _
      (whole_region L R cubicR moving observer targetLocal boundary mate selected
        (target_region L moving localField targetLocal selected region local_eq) noSeam c)

def physicalClassEquiv (first : Coloring (series L R)) :
    {c : Cell L R cubicR observer localField boundary mate // History (series L R) first c.field} ≃
    {c : Cell L R cubicR observer targetLocal boundary mate // History (series L R) first c.field} where
  toFun c := ⟨(cellEquiv L R cubicR moving observer localField targetLocal boundary mate selected region noSeam local_eq) c.val,
    .step c.property moving _ (whole_region L R cubicR moving observer localField boundary mate selected region noSeam c.val)⟩
  invFun c := ⟨(cellEquiv L R cubicR moving observer localField targetLocal boundary mate selected region noSeam local_eq).symm c.val,
    .step c.property moving _ (whole_region L R cubicR moving observer targetLocal boundary mate selected
      (target_region L moving localField targetLocal selected region local_eq) noSeam c.val)⟩
  left_inv c := Subtype.ext ((cellEquiv L R cubicR moving observer localField targetLocal boundary mate selected region noSeam local_eq).symm_apply_apply c.val)
  right_inv c := Subtype.ext ((cellEquiv L R cubicR moving observer localField targetLocal boundary mate selected region noSeam local_eq).apply_symm_apply c.val)

include region noSeam local_eq in
theorem physical_class_counts (first : Coloring (series L R)) :
    Nat.card {c : Cell L R cubicR observer localField boundary mate // History (series L R) first c.field} =
    Nat.card {c : Cell L R cubicR observer targetLocal boundary mate // History (series L R) first c.field} :=
  Nat.card_congr (physicalClassEquiv L R cubicR moving observer localField targetLocal boundary mate
    selected region noSeam local_eq first)

end
end Mettapedia.GraphTheory.FourColor.PortTangleKempeLocalCount
