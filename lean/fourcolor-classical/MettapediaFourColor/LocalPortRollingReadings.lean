import MettapediaFourColor.LocalPortRollingCurrent

/-!
# Identifying each term of the recurrence with an actual edge
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
namespace Current

variable {W : Type} {G H : SimpleGraph W} {P : (W → Ink) → Prop}
  {a b c d x y : W} {X : W → W → ℤ}

def atTriangle (X : W → W → ℤ) (G : SimpleGraph W) (a b c : W) : Scores :=
  fun i l => X (![a, b, c] i) (paste (out G a b c) ![a, b, c] l)

abbrev Uses (i : Fin 3) (t : Rolling.Site 9 3) :=
  match t with
  | .inl j => tile.AtCell i (tile.rim j)
  | .inr _ => True

variable [Fintype W] [DecidableEq W]

theorem readings (s : Six G a b c) (st : Stable (star G a b c).graph P)
    {i : Fin 3} {t : Rolling.Site 9 3} (use : Uses i t) :
    scores (population (star G a b c) P) i t =
    64 * atTriangle (Moment.count P G) G a b c i t := by
  have name : Named (layout tile) (out G a b c) ![a, b, c] i t := by
    cases t with
    | inl l => exact s.names _ _ use
    | inr j => exact s.patch.named_centre j
  exact s.patch.read_count st name

theorem native_rule (s : Six G a b c) (st : Stable (star G a b c).graph P)
    (r : Rule (scores (population (star G a b c) P))) :
    Rule (atTriangle (Moment.count P G) G a b c) := by
  obtain ⟨h,i,j,k,l⟩ := r
  have e := readings (i := 1) (t := .inl 8) s st (by unfold Uses; decide +kernel)
  have f := readings (i := 2) (t := .inl 8) s st (by unfold Uses; decide +kernel)
  have g := readings (i := 2) (t := .inl 2) s st (by unfold Uses; decide +kernel)
  have u := readings (i := 2) (t := .inl 0) s st (by unfold Uses; decide +kernel)
  have v := readings (i := 2) (t := .inl 1) s st (by unfold Uses; decide +kernel)
  have q (m n) := readings (i := m) (t := .inr n) s st trivial
  simp only [e,f,g,u,v,q] at h i j k l
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem native_source (s : Six G a b c) (st : Stable (star G a b c).graph P)
    (r : Source (scores (population (star G a b c) P))) :
    Source (atTriangle (Moment.count P G) G a b c) := by
  obtain ⟨h,i⟩ := r
  have e := readings (i := 0) (t := .inl 5) s st (by unfold Uses; decide +kernel)
  have q (m n) := readings (i := m) (t := .inr n) s st trivial
  simp only [e,q] at h i
  exact ⟨by omega,by omega⟩

end Current

end
end FourColor.Augment.Local.Port.Dual.Rolling
