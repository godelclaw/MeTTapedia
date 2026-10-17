import Mettapedia.GraphTheory.FourColor.PortTangleKempeSewnCount

/-! # One palette change transports the entire count cell

The local field, exterior word and observed colour pair change together.
The actual exterior matching and original physical history class are
retained. The inverse is the same global pair swap.
-/
namespace Mettapedia.GraphTheory.FourColor.PortTangleKempePaletteCount

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24HexagonPairingTargetAwareBoundary PortTangleKempeHistory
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

theorem global_left (c : Coloring (series L R)) (moving : TaitColorPair) :
    restrict₁ L R (globalSwitch (series L R) c moving) =
      globalSwitch L (restrict₁ L R c) moving := by
  apply Coloring.ext'
  funext d
  exact (globalSwitch_color (series L R) c moving (emb₁ d)).trans
    (globalSwitch_color L (restrict₁ L R c) moving d).symm

theorem global_right (c : Coloring (series L R)) (moving : TaitColorPair) :
    restrict₂ L R (globalSwitch (series L R) c moving) =
      globalSwitch R (restrict₂ L R c) moving := by
  apply Coloring.ext'
  funext d
  exact (globalSwitch_color (series L R) c moving (emb₂ d)).trans
    (globalSwitch_color R (restrict₂ L R c) moving d).symm

def movedWord (moving : TaitColorPair) (q : J ⊕ Z → Color) : J ⊕ Z → Color :=
  fun p => Color.swap moving.colors.1 moving.colors.2 (q p)

theorem word_twice (moving : TaitColorPair) (q : J ⊕ Z → Color) :
    movedWord moving (movedWord moving q) = q := by
  have twice : ∀ (p : TaitColorPair) (x : Color),
      Color.swap p.colors.1 p.colors.2 (Color.swap p.colors.1 p.colors.2 x) = x := by decide +kernel
  funext p
  exact twice moving (q p)

variable (cubicR : IsCubic R) (moving observer targetObserver : TaitColorPair)
  (localField targetLocal : Coloring L) (boundary targetBoundary : J ⊕ Z → Color)
  (mate : J ⊕ Z → J ⊕ Z)
  (local_eq : globalSwitch L localField moving = targetLocal)
  (word_eq : movedWord moving boundary = targetBoundary)
  (pair_eq : conjugate moving observer = targetObserver)

def mapCell (c : Cell L R cubicR observer localField boundary mate) :
    Cell L R cubicR targetObserver targetLocal targetBoundary mate where
  field := globalSwitch (series L R) c.field moving
  proper := (globalSwitch_history (series L R) c.field moving).isProper _ c.proper
  local_eq := (global_left L R c.field moving).trans
    ((congrArg (globalSwitch L · moving) c.local_eq).trans local_eq)
  boundary_eq := by
    rw [global_right]
    funext p
    exact (globalSwitch_color R (restrict₂ L R c.field) moving (.inr p)).trans
      ((congrArg (Color.swap moving.colors.1 moving.colors.2) (congrFun c.boundary_eq p)).trans
        (congrFun word_eq p))
  mate_eq := by
    have congruent (a b : Coloring R) (ha : IsProper a) (hb : IsProper b)
        (same : a = b) : physicalMate R cubicR a ha targetObserver =
          physicalMate R cubicR b hb targetObserver := by cases same;rfl
    have same := mate_global R cubicR (restrict₂ L R c.field)
      (isProper_restrict₂ L R c.proper) moving observer
    rw [pair_eq,c.mate_eq] at same
    exact (congruent _ _ _
      ((globalSwitch_history R (restrict₂ L R c.field) moving).isProper _
        (isProper_restrict₂ L R c.proper)) (global_right L R c.field moving)).trans same

include local_eq in
theorem back_local : globalSwitch L targetLocal moving = localField := by
  rw [← local_eq]
  exact globalSwitch_involutive L moving localField

include word_eq in
theorem back_word : movedWord moving targetBoundary = boundary := by
  rw [← word_eq]
  exact word_twice moving boundary

include pair_eq in
theorem back_pair : conjugate moving targetObserver = observer := by
  rw [← pair_eq]
  exact conjugate_twice moving observer

def cellEquiv : Cell L R cubicR observer localField boundary mate ≃
    Cell L R cubicR targetObserver targetLocal targetBoundary mate where
  toFun := mapCell L R cubicR moving observer targetObserver localField targetLocal boundary targetBoundary
    mate local_eq word_eq pair_eq
  invFun := mapCell L R cubicR moving targetObserver observer targetLocal localField targetBoundary boundary
    mate (back_local L moving localField targetLocal local_eq) (back_word moving boundary targetBoundary word_eq)
    (back_pair moving observer targetObserver pair_eq)
  left_inv c := by apply Cell.ext;exact globalSwitch_involutive (series L R) moving c.field
  right_inv c := by apply Cell.ext;exact globalSwitch_involutive (series L R) moving c.field

def physicalClassEquiv (first : Coloring (series L R)) :
    {c : Cell L R cubicR observer localField boundary mate // History (series L R) first c.field} ≃
    {c : Cell L R cubicR targetObserver targetLocal targetBoundary mate // History (series L R) first c.field} where
  toFun c := ⟨(cellEquiv L R cubicR moving observer targetObserver localField targetLocal boundary targetBoundary
      mate local_eq word_eq pair_eq) c.val,
    c.property.trans _ (globalSwitch_history (series L R) c.val.field moving)⟩
  invFun c := ⟨(cellEquiv L R cubicR moving observer targetObserver localField targetLocal boundary targetBoundary
      mate local_eq word_eq pair_eq).symm c.val,
    c.property.trans _ (globalSwitch_history (series L R) c.val.field moving)⟩
  left_inv c := Subtype.ext ((cellEquiv L R cubicR moving observer targetObserver localField targetLocal boundary
    targetBoundary mate local_eq word_eq pair_eq).symm_apply_apply c.val)
  right_inv c := Subtype.ext ((cellEquiv L R cubicR moving observer targetObserver localField targetLocal boundary
    targetBoundary mate local_eq word_eq pair_eq).apply_symm_apply c.val)

include local_eq word_eq pair_eq in
theorem physical_class_counts (first : Coloring (series L R)) :
    Nat.card {c : Cell L R cubicR observer localField boundary mate // History (series L R) first c.field} =
    Nat.card {c : Cell L R cubicR targetObserver targetLocal targetBoundary mate // History (series L R) first c.field} :=
  Nat.card_congr (physicalClassEquiv L R cubicR moving observer targetObserver localField targetLocal
    boundary targetBoundary mate local_eq word_eq pair_eq first)

end
end Mettapedia.GraphTheory.FourColor.PortTangleKempePaletteCount
