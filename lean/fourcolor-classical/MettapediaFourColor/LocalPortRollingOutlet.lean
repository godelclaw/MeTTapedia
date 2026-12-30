import MettapediaFourColor.LocalPortRollingZone

/-!
# A common launch with room beyond every sequence of gains
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

namespace Passage
open Triple (Blocked dart rate Lead)
variable {W : Type} {G : SimpleGraph W} {R : Data G} [G.LocallyFinite]
  {P : (W → Ink) → Prop} {S : W → Prop} {e a b : G.Dart} {n : ℕ}

variable {A : Finset G.Dart} {useStrips : Bool} {x h : W} {t : ℕ}

variable {wall : W → Prop} {c : ℕ}

theorem Walk.paid [Finite W] (path : Walk R S useStrips e a n)
    (geo : WheelGeometricDomain.Data R) (stop : Stops R S A useStrips wall c)
    (enough : 11 * (c + t) ≤ n) (no : ¬Away G S wall a.fst a.snd t) :
    ∃ i : ℚ, i < 1 ∧ Tree R S A useStrips e i := by
  obtain ⟨i,hi,loop⟩ := (barrier geo stop a.adj.symm no).flip
  obtain ⟨d,h,circuit⟩ := path.back loop
  exact ⟨_,(mul_le_mul_of_nonneg_left hi h.1).trans_lt (h.pay enough),circuit⟩

/-- One launch works against every walk, stopping region and affordable length.
The predicate involves only incidences, degrees and the rotation. -/
def Exposed (R : Data G) (S : W → Prop) (A : Finset G.Dart) (useStrips : Bool)
    (e : G.Dart) : Prop :=
  ∀ ⦃a n c t wall⦄, Walk R S useStrips e a n → Stops R S A useStrips wall c →
    11 * (c + t) ≤ n → Away G S wall a.fst a.snd t

theorem Exposed.escape [Finite W] (pivot : Exposed R S A useStrips e)
    (geo : WheelGeometricDomain.Data R) (w : Walk R S useStrips e a n)
    (enough : 11 * (c + t) ≤ n) :
    Away G S (fun h => Zone G S A h c) a.fst a.snd t :=
  pivot w (stops geo S A useStrips c) enough

theorem Away.off (r : Away G S wall x h t) : ¬wall h := by
  cases r <;> assumption

theorem Exposed.clear [Finite W] (pivot : Exposed R S A useStrips e)
    (geo : WheelGeometricDomain.Data R) (w : Walk R S useStrips e a n)
    (enough : 11 * c ≤ n) : ¬Zone G S A a.snd c :=
  (pivot.escape (t := 0) geo w (c := c) enough).off

theorem Exposed.eleven [Finite W] (pivot : Exposed R S A true e)
    (geo : WheelGeometricDomain.Data R) (s : Strip G S e a n) (enough : 11 ≤ n) :
    Away G S (fun h => Zone G S A h 0) a.fst a.snd 2 :=
  pivot.escape geo (.strip rfl s) (by omega)

def Costly (R : Data G) (S : W → Prop) (A : Finset G.Dart) (useStrips : Bool)
    (e : G.Dart) := ∀ ⦃i⦄, Tree R S A useStrips e i → 1 ≤ i

theorem Costly.exposed [Finite W] (limit : Costly R S A useStrips e)
    (geo : WheelGeometricDomain.Data R) : Exposed R S A useStrips e := by
  intro g n c t wall path stop enough
  by_contra no
  obtain ⟨_,less,tree⟩ := path.paid geo stop enough no
  exact less.not_ge (limit tree)

theorem exposed [Fintype W] [DecidableEq W] (disk : Disks R) (cuts : Moment.Opposite.Cuts R)
    (strip : useStrips = true → Current.Passed ∧ Plane R)
    (blocked : Blocked R S P) (source : e ∈ A) (pos : 0 < rate P e) :
    ∃ a ∈ A, 0 < rate P a ∧ Exposed R S A useStrips a := by
  obtain ⟨a,ma,high,limit⟩ := largest disk cuts strip blocked source pos
  exact ⟨a,ma,high,Costly.exposed (@limit) blocked.atlas.geo⟩

end Passage

end
end FourColor.Augment.Local.Port.Dual.Rolling
