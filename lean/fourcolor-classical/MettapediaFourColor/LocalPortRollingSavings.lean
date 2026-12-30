import MettapediaFourColor.LocalPortRollingExpense

/-!
# Joint repair for a family of branching returns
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


variable {A : Finset G.Dart} {useStrips : Bool} {p : W → Ink}

/-- A geometric condition. No opening or choice of colours occurs in it. -/
def Saving (R : Data G) (S : W → Prop) (A : Finset G.Dart) (useStrips : Bool) :=
  ∀ e ∈ A, ∃ i : ℚ, i < 1 ∧ Tree R S A useStrips e i

variable (disk : Disks R) (cuts : Moment.Opposite.Cuts R)
  (strip : useStrips = true → Current.Passed ∧ Plane R)
include disk cuts strip

/-- All trees rooted at the same maximal dart must cover at least one unit.
The class P and the largest count are fixed before selecting a tree. -/
theorem largest [Fintype W] [DecidableEq W] (blocked : Blocked R S P) (source : e ∈ A)
    (pos : 0 < rate P e) :
    ∃ a ∈ A, 0 < rate P a ∧ ∀ {i}, Tree R S A useStrips a i → 1 ≤ i := by
  obtain ⟨a,ma,cap⟩ := A.exists_max_image (rate P) ⟨e,source⟩
  have high := pos.trans_le (cap _ source)
  refine ⟨a,ma,high,?_⟩
  intro i r
  have gt : 0 < (rate P a : ℚ) := by exact_mod_cast high
  apply le_of_mul_le_mul_right _ gt
  rw [one_mul]
  exact r.cost disk cuts strip blocked cap

theorem Saving.repair [Finite W] (saving : Saving R S A useStrips)
    (atlas : Triple.Atlas R) (source : e ∈ A) (start : Defect G e.fst e.snd p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite W
  by_contra fail
  let P := Vertex.Route (erase G S) p
  have blocked : Blocked R S P := ⟨atlas,.orbit _ p,fun q r ok => fail ⟨q,r,ok⟩⟩
  have pos : 0 < rate P e := counted.mpr ⟨p,start,.refl⟩
  obtain ⟨a,ma,_,high⟩ := largest disk cuts strip blocked source pos
  obtain ⟨_,small,r⟩ := saving a ma
  exact small.not_ge (high r)

omit disk cuts strip in
theorem plain_repair [Finite W] (free : Saving R S A false)
    (atlas : Triple.Atlas R) (disk : Disks R) (cuts : Moment.Opposite.Cuts R)
    (source : e ∈ A) (start : Defect G e.fst e.snd p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q :=
  free.repair disk cuts (by simp) atlas source start

end Passage

end
end FourColor.Augment.Local.Port.Dual.Rolling
