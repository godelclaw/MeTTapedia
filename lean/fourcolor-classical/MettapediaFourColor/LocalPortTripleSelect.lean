import MettapediaFourColor.LocalPortTriplePathways

/-!
# Selection among competing groups

Start on a spoke entering a selected set of fives. If each member
can travel to a triple at a seven with its opposite pair selected,
there is a complete colouring in the same exterior class. The
return at each destination may use a different centre. A single
simple return path need not be supplied.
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

def Sends (R : Data G) (S B : W → Prop) (x : W) : Prop :=
  ∃ h J Y, Rows R h J Y ∧ S h ∧ (∀ i : Fin 7, i.val < 3 → S (J i)) ∧
    Thin G S (J 1) ∧ Relation.ReflTransGen (Passage R S) x (J 1) ∧ B (J 4) ∧ B (J 5)

variable {B : W → Prop}

theorem Sends.feed (tri : Triangular R) (step : Sends R S B e.snd) :
    ∃ a b : G.Dart, B a.snd ∧ B b.snd ∧ Feeds R S e a b := by
  obtain ⟨_,_,_,row,sh,sj,m,c,v,w⟩ := step
  exact ⟨dart (row.wheel.spoke 4),dart (row.wheel.spoke 5),v,w,_,_,_,
    route tri c m e.adj (row.wheel.spoke 1),.seven row sh sj,.refl _,.refl _⟩

theorem select [Finite W] (atlas : Atlas R) (source : B e.snd)
    (start : Defect G e.fst e.snd p) :
    (∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q) ∨
    (∃ a : G.Dart, B a.snd ∧ ¬Sends R S B a.snd ∧
      ∃ q, Vertex.Route (erase G S) p q ∧ Defect G a.fst a.snd q) := by
  classical
  let _ := Fintype.ofFinite W
  let _ : Finite G.Dart := Finite.of_injective (fun d => d.toProd)
    (fun d f t => by cases d; cases f; cases t; rfl)
  let _ := Fintype.ofFinite G.Dart
  let H := erase G S
  let P := Vertex.Route H p
  by_cases done : ∃ q, P q ∧ Vertex.Proper G q
  · exact .inl done
  have d : Blocked R S P := ⟨atlas,.orbit H p,fun q t ok => done ⟨q,t,ok⟩⟩
  let A := Finset.univ.filter (fun a : G.Dart => B a.snd)
  have mem (a : G.Dart) : a ∈ A ↔ B a.snd := by simp [A]
  have entry := (mem e).mpr source
  obtain ⟨a,ha,maximal⟩ := A.exists_max_image (rate P) ⟨e,entry⟩
  have pos : 0 < rate P a := lt_of_lt_of_le (counted.mpr ⟨p,start,.refl⟩) (maximal e entry)
  obtain ⟨q,ok,t⟩ := counted.mp pos
  refine .inr ⟨a,(mem a).mp ha,?_,q,t,ok⟩
  intro step
  obtain ⟨b,c,hb,hc,f⟩ := Sends.feed (e := a) atlas.geo.triangular step
  have l := maximal b ((mem b).mpr hb)
  have m := maximal c ((mem c).mpr hc)
  have g := f.grow d
  omega

theorem all_send [Finite W] (atlas : Atlas R) (source : B e.snd)
    (sends : ∀ x, B x → Sends R S B x) (start : Defect G e.fst e.snd p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  rcases select (e := e) (S := S) atlas source start with done|⟨a,ha,n,_⟩
  · exact done
  exact (n (sends _ ha)).elim

end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
