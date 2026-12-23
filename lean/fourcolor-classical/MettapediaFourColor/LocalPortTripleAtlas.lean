import MettapediaFourColor.LocalPortTripleDisk
import MettapediaFourColor.LocalPortMomentEscape

/-!
# Comparing openings on a common exterior

A set S specifies the centres allowed to be isolated. It can contain
several overlapping patches. A single predicate P on complete labelled
colourings is used for all of them. The estimates hold for each
individual Kempe class on the graph with these centres isolated.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Triangle.Frame (write writes restore)
variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y u v s : W}
  {z : Fin 7 → W} {P : (W → Ink) → Prop}
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
variable {R : Data G} {h : W} {J Y : Fin 7 → W}
  {S : W → Prop} {r : Fin 6 → W} {e a b : G.Dart}
variable [G.LocallyFinite]

structure Atlas (R : Data G) : Prop where
  geo : WheelGeometricDomain.Data R
  five : ∀ {h} {l : Fin 5 → W}, RimAt R h l → Divides (erase G (· = h)) l
  six : ∀ {h} {l : Fin 6 → W}, RimAt R h l → Divides (erase G (· = h)) l
  triangle : ∀ {x y h z}, Triangle.Rows R x y h z → Divides (erase G (Triangle.inside x y h)) z
  seven : ∀ {h J Y}, Rows R h J Y → PlanarCuts (off G (J 2) (J 1) (J 0)) (sites h J Y)

omit [G.LocallyFinite] in
theorem restrict [Finite W] {I : W → Prop} (st : Stable (erase G S) P) (sub : ∀ ⦃v⦄, I v → S v) :
    Stable (erase G I) P :=
  st.larger (fun _ _ g => ⟨fun a => g.1 (sub a),fun b => g.2.1 (sub b),g.2.2⟩)

structure Blocked (R : Data G) (S : W → Prop) (P : (W → Ink) → Prop) : Prop where
  atlas : Atlas R
  stable : Stable (erase G S) P
  no : ∀ p, P p → ¬Vertex.Proper G p

namespace Blocked

variable (d : Blocked R S P)
include d

theorem at_one [Finite W] (sh : S h) : Stable (erase G (· = h)) P :=
  restrict d.stable fun _ e => e.symm ▸ sh

variable [Fintype W] [DecidableEq W]

theorem pentagon (sh : S h) (deg : G.degree h = 5)
    (a : G.Adj h x) (b : G.Adj h y) : count P G h x = count P G h y := by
  obtain ⟨l,o,e⟩ := RimAt.around d.atlas.geo deg a
  obtain ⟨i,rfl⟩ := o.covers b
  rw [← e]
  have next (j : Fin 5) : count P G h (l j) = count P G h (l (j+1)) := by
    simpa only [zero_add,add_comm 1 j] using (o.add j).five_counts d.atlas.geo.triangular
      (d.atlas.five (o.add j)) (d.at_one sh) d.no
  have f1 := next 0
  have f2 := f1.trans (next 1)
  have f3 := f2.trans (next 2)
  have f4 := f3.trans (next 3)
  fin_cases i
  exacts [rfl,f1,f2,f3,f4]

theorem balance (sh : S h) (c : RimAt R h r) :
    count P G h (r 0) + count P G h (r 1) = count P G h (r 3) + count P G h (r 4) := by
  have eq := c.six_counts d.atlas.geo.triangular (d.atlas.six c) (d.at_one sh) d.no
  have e : count P G h (r 2) - count P G h (r 5) = count P G h (r 4) - count P G h (r 1) :=
    (c.add 2).six_counts d.atlas.geo.triangular (d.atlas.six (c.add 2)) (d.at_one sh) d.no
  omega

theorem flanks (sh : S h) (c : RimAt R h r)
    (sr : S (r 0)) (ss : S (r 1)) (l : G.degree (r 0) = 5) (m : G.degree (r 1) = 5) :
    count P G h (r 5) + count P G h (r 2) = 3 * count P G h (r 0) := by
  obtain ⟨z,f,left,right⟩ := Triangle.glue d.atlas.geo c l m
  have st : Stable (erase G (Triangle.inside (r 0) (r 1) h)) P := by
    apply restrict d.stable
    rintro i (rfl|rfl|rfl)
    exacts [sr,ss,sh]
  have eq := (f.frame d.atlas.geo).class_identity (d.atlas.triangle f) st d.no
  have edge : G.Adj (r 0) (r 1) := c.edge d.atlas.geo.triangular 0
  rw [left,right,d.pentagon sr l edge (c.spoke 0).symm,symmetric _ _ (r 0) h] at eq
  exact eq

theorem across (sh : S h) (row : Rows R h J Y)
    (sj : ∀ i : Fin 7, i.val < 3 → S (J i)) :
    3 * count P G h (J 1) ≤ count P G h (J 4) + count P G h (J 5) := by
  have st : Stable (common G (J 2) (J 1) (J 0) h) P := by
    apply restrict d.stable
    rintro i ((rfl|rfl|rfl)|rfl)
    exacts [sj 2 (by decide),sj 1 (by decide),sj 0 (by decide),sh]
  rw [symmetric _ _ h (J 1)]
  exact row.seven.grow st d.no (d.atlas.seven row)

end Blocked
end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
