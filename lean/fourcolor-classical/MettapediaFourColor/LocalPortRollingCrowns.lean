import MettapediaFourColor.LocalPortRollingOutlet

/-!
# A geometric test at sevens with three consecutive pentagons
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

open EvenWheelBoundaryReading
variable {d : G.Dart}

/-- Read three consecutive neighbours of a seven, with the marked
site at the middle five. The other end of the marked edge is free. -/
structure Crown (R : Data G) (S : W → Prop) (e d : G.Dart) : Prop where
  hub : G.degree d.fst = 7
  five : ∀ i : Fin 7, i.val < 3 → G.degree (petal (n := 2) R d i) = 5
  middle : e.fst = petal (n := 2) R d 1
  top : S d.fst
  base : ∀ i : Fin 7, i.val < 3 → S (petal (n := 2) R d i)


theorem carry (same : e.fst = a.fst) (sh : S a.fst) (deg : G.degree a.fst = 5) :
    Lead R S e a := by
  rcases e with ⟨⟨x,y⟩,xy⟩
  rcases a with ⟨⟨u,v⟩,uv⟩
  change x = u at same
  subst u
  exact .five sh deg xy uv

variable [Finite W]

theorem Crown.send (b : Crown R S e d) (geo : WheelGeometricDomain.Data R)
    (disk : Disks R) (i : Fin 7) (out : i = 4 ∨ i = 5) :
    ∃ a : G.Dart, a.snd = petal (n := 2) R d i ∧ Moment.Opposite.Send R S e a := by
  let row := Triple.read_row geo d b.hub b.five
  let r := Triple.read_order geo d b.hub
  let f : Triple.Turn R S d.fst _ _ := ⟨row,r,disk r,b.top,b.base⟩
  refine ⟨dart (row.wheel.spoke i),rfl,.via f i out ?_ (.refl _)⟩
  have move : Lead R S e (dart (row.wheel.spoke 1)).symm :=
    carry b.middle (b.base 1 (by decide)) (b.five 1 (by decide))
  exact .trans move (.flip _)

/-- Both opposite sites of every crown on the pivot avoid the entire
zero-cost pentagon region and every hexagon attached to it along two
consecutive spokes. No strip tests are needed for this implication. -/
theorem Exposed.crown (pivot : Exposed R S A useStrips e)
    (geo : WheelGeometricDomain.Data R) (disk : Disks R) (b : Crown R S e d)
    (i : Fin 7) (out : i = 4 ∨ i = 5) : ¬Zone G S A (petal (n := 2) R d i) 1 := by
  obtain ⟨a,eq,s⟩ := b.send geo disk i out
  rw [← eq]
  exact pivot.clear geo (.send s) (by decide)

/-- Every marked dart sees a crown with at least one blocked exit. -/
def Enclosed (R : Data G) (S : W → Prop) (A : Finset G.Dart) : Prop :=
  ∀ e ∈ A, ∃ d, Crown R S e d ∧ ∃ i : Fin 7, (i = 4 ∨ i = 5) ∧
    Zone G S A (petal (n := 2) R d i) 1

theorem Enclosed.repair {p : W → Ink} (held : Enclosed R S A)
    (atlas : Triple.Atlas R) (disk : Disks R) (cuts : Moment.Opposite.Cuts R)
    (source : e ∈ A) (start : Defect G e.fst e.snd p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite W
  by_contra fail
  let P := Vertex.Route (erase G S) p
  have blocked : Blocked R S P := ⟨atlas,.orbit _ p,fun q r ok => fail ⟨q,r,ok⟩⟩
  have pos : 0 < rate P e := counted.mpr ⟨p,start,.refl⟩
  obtain ⟨a,ma,_,pivot⟩ := exposed (useStrips := false) disk cuts (by simp) blocked source pos
  obtain ⟨d,b,i,out,stop⟩ := held a ma
  exact pivot.crown atlas.geo disk b i out stop

end Passage

end
end FourColor.Augment.Local.Port.Dual.Rolling
