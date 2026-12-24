import MettapediaFourColor.LocalPortCirculation

/-!
# Choosing between short contacts

The input can travel along fives or cross a six between opposite
pairs of fives. From there it can use a triple at a seven or take
either end of a pair of fives at a six. In the latter case the next
six has two exits opposite the triangle just traversed.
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

variable {B : W → Prop} {t : Fin 6 → W} {w : G.Dart}

/-- The two exits may return to different members of the selected set. -/
inductive Offers (R : Data G) (S B : W → Prop) (x : W) : Prop
  | seven : Sends R S B x → Offers R S B x
  | next {h : W} {r t : Fin 6 → W} :
      Adjacent R S h r → Second R S h (r 1) (r 2) t →
      Relation.ReflTransGen (Passage R S) x (r 1) →
      B (t 3) → B (t 4) → Offers R S B x
  | prev {h : W} {r t : Fin 6 → W} :
      Adjacent R S h r → Second R S h (r 0) (r 5) t →
      Relation.ReflTransGen (Passage R S) x (r 0) →
      B (t 3) → B (t 4) → Offers R S B x

theorem Offers.dispatch (tri : Triangular R) (step : Offers R S B e.snd) :
    ∃ a b w : G.Dart, B a.snd ∧ B b.snd ∧ Dispatch R S e a b w := by
  cases step with
  | seven step =>
    obtain ⟨a,b,l,m,f⟩ := Sends.feed (e := e) tri step
    exact ⟨a,b,e,l,m,.fork f⟩
  | next f m back l n =>
    have link := route tri back f.right e.adj (f.row.spoke 1)
    exact ⟨_,_,_,l,n,.via link (.next f m) (.refl _) (.refl _)⟩
  | prev f m back l n =>
    have link := route tri back f.left e.adj (f.row.spoke 0)
    exact ⟨_,_,_,l,n,.via link (.prev f m) (.refl _) (.refl _)⟩

/-- Either select a single edge that works for all its starts, or
exhibit a selected vertex from which none of the allowed patterns
sends both exits back to the set. -/
theorem choose_source [Finite W] (atlas : Atlas R) (source : B e.snd) :
    (∃ w : G.Dart, Touch S w ∧
      ∀ p, Defect G w.fst w.snd p → ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q) ∨
    (∃ a : G.Dart, B a.snd ∧ ¬Offers R S B a.snd) := by
  classical
  by_cases stop : ∃ a : G.Dart, B a.snd ∧ ¬Offers R S B a.snd
  · exact .inr stop
  let _ : Finite G.Dart := Finite.of_injective (fun d => d.toProd)
    (fun d f t => by cases d; cases f; cases t; rfl)
  let _ := Fintype.ofFinite G.Dart
  let A := Finset.univ.filter (fun a : G.Dart => B a.snd)
  have mem (a : G.Dart) : a ∈ A ↔ B a.snd := by simp [A]
  have net : Circulates R S A := by
    intro i hi
    have ib := (mem i).mp hi
    have step : Offers R S B i.snd := Classical.byContradiction fun no => stop ⟨i,ib,no⟩
    obtain ⟨a,b,w,ha,hb,f⟩ := Offers.dispatch (e := i) atlas.geo.triangular step
    exact ⟨a,(mem a).mpr ha,b,(mem b).mpr hb,w,f⟩
  obtain ⟨w,touch,_,win⟩ := net.choose ⟨e,(mem e).mpr source⟩ atlas
  exact .inl ⟨w,touch,win⟩

/-- A return from just one exit suffices when the two exits are
adjacent fives. The start is at spoke four, away from the pair. -/
theorem return_next [Finite W] (atlas : Atlas R) (f : Adjacent R S h r)
    (m : Second R S h (r 1) (r 2) t)
    (l : Thin G S (t 3)) (n : Thin G S (t 4))
    (back : Relation.ReflTransGen (Passage R S) (t 3) (r 1))
    (start : Defect G h (r 4) p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite W
  let P := Vertex.Route (erase G S) p
  by_contra miss
  have d : Blocked R S P := ⟨atlas,.orbit _ _,fun q r ok => miss ⟨q,r,ok⟩⟩
  have tri := atlas.geo.triangular
  have a := route tri back f.right (m.row.spoke 3) (f.row.spoke 1)
  have adj : G.Adj (t 3) (t 4) := m.row.edge tri 3
  have b := same (R := R) n l adj.symm (m.row.spoke 4) (m.row.spoke 3)
  have z := ((Dispatch.next f m).tight d (a.compare d) ((b.trans a).compare d)).2.2
  exact z.not_gt (counted.mpr ⟨p,start,.refl⟩)

end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
