import MettapediaFourColor.StraightAxisMark

/-!
# Two actual quotient colourings from one aligned exterior
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

open Port.Dual Port.Dual.Moment
variable {R : Data G} {x h : V} {p : V → Ink}

namespace Strip

/-- Both quotient fields are witnessed on the same exterior. The
first is read from the given input without changing any live vertex. -/
def ReturnPair (s : Strip G 1) (t : s.Seat) (p : V → Ink) :=
  ∃ (q r : s.Label → Ink) (f : V → Ink), Vertex.Proper s.quotient q ∧
    Vertex.Proper s.quotient r ∧ Window.Travel s.opened p 5 f ∧
    (s.window t).Turned p f ∧
    (∀ i, s.Off i → q (s.label i) = p i) ∧
    (∀ i, s.Off i → r (s.label i) = f i) ∧ s.OppositeReading q r

theorem return_pair {s : Strip G 1} (t : s.Seat) (disk : (s.window t).Disk)
    (ok : Vertex.Proper s.opened p) (e : (s.window t).Paired p)
    (no : ¬s.Finish p) : s.ReturnPair t p := by
  obtain ⟨q,a,b⟩ := refold t ok e
  have blocked : ¬(s.window t).Short p := fun h => no (finish t ok h)
  obtain ⟨f,path,prop,turned⟩ := Window.change_side disk ok e blocked
  obtain ⟨r,c,d⟩ := refold t prop turned.paired
  refine ⟨q,r,f,a,c,path,turned,b,d,?_⟩
  unfold OppositeReading
  rw [b _ (s.side 0 (by decide)).1,d _ (s.side 0 (by decide)).1,
      b _ (s.side 1 le_rfl).1,d _ (s.side 1 le_rfl).1,
      b _ s.back_off.2.2,d _ s.back_off.2.2,b _ s.back_off.1,d _ s.back_off.1]
  exact ⟨turned.left,turned.front,turned.back,turned.change⟩

end Strip

def Reversed (R : Data G) (x h : V) (p : V → Ink) :=
  ∃ (s : Strip G 1) (t : s.Seat), s.c 0 = x ∧ s.c 1 = h ∧ s.Facing R ∧
    s.ReturnPair t p

/-- Two fillings of one punctured field, each with a single defect. -/
def Choice (G : SimpleGraph V) (h x y : V) (p : V → Ink) :=
  ∃ f g, Defect G h x f ∧ Defect G h y g ∧
    ∀ j, j ≠ h → f j = p j ∧ g j = p j

theorem choice {z : Fin 6 → V} (row : RimAt R h z) {i : Fin 6}
    (ok : Vertex.Proper (erase G (· = h)) p) (all : Moment.Full (p ∘ z))
    (a : Axes.Axis (p ∘ z) i) : Choice G h (z i) (z (i+3)) p := by
  obtain ⟨f,b,d⟩ := Axial.mark row ok all a
  obtain ⟨g,c,e⟩ := Axial.mark row ok all (Axes.across _ _ a)
  exact ⟨f,g,b,c,fun _ n => ⟨d _ n,e _ n⟩⟩

end
end FourColor.Augment.Local.Straight
