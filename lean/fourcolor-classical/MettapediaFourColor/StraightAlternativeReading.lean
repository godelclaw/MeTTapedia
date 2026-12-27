import MettapediaFourColor.StraightTurned

/-!
# A complete repair or a different colouring of the contracted sphere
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

namespace Strip
variable (s : Strip G 1)

open Window
variable {s} (t : s.Seat) {p : V → Ink} {q : s.Label → Ink}

def Finish (s : Strip G 1) (p : V → Ink) :=
  ∃ (n : ℕ) (f : V → Ink) (g : G.Coloring Ink), n ≤ 5 ∧
    Window.Travel s.opened p n f ∧ ∀ i, s.Off i → g i = f i

theorem finish (ok : Vertex.Proper s.opened p) (h : (s.window t).Short p) :
    s.Finish p := by
  obtain ⟨n,f,l,move,fill⟩ := h
  obtain ⟨g,b⟩ := recover t (Vertex.route_proper ok move.route) fill
  exact ⟨n,f,g,l,move,b⟩

/-- The new reading differs from every global palette permutation
of the old one, as witnessed by two fixed quotient vertices. -/
def OppositeReading (s : Strip G 1) (q r : s.Label → Ink) :=
  r (s.label (s.l 0)) = q (s.label (s.l 0)) ∧
  r (s.label (s.l 1)) = q (s.label (s.l 1)) ∧
  r (s.label s.last) ≠ q (s.label s.last) ∧
  ¬ (r (s.label s.last) = r (s.label s.z) ↔ q (s.label s.last) = q (s.label s.z))

def Alternative (s : Strip G 1) (t : s.Seat) (q : s.Label → Ink) :=
  ∃ (f : V → Ink) (r : s.Label → Ink), Vertex.Proper s.quotient r ∧
    Window.Travel s.opened (q ∘ s.label) 5 f ∧ (s.window t).Turned (q ∘ s.label) f ∧
    (∀ i, s.Off i → r (s.label i) = f i) ∧ s.OppositeReading q r

theorem repair_or_return (disk : (s.window t).Disk) (ok : Vertex.Proper s.quotient q) :
    s.Finish (q ∘ s.label) ∨ s.Alternative t q := by
  obtain ⟨good,pair⟩ := exposed t (s.read q ok)
  by_cases short : (s.window t).Short (q ∘ s.label)
  · exact .inl (finish t good short)
  obtain ⟨f,path,prop,turned⟩ := change_side disk good pair short
  obtain ⟨r,proper,agree⟩ := refold t prop turned.paired
  right
  refine ⟨f,r,proper,path,turned,agree,?_⟩
  unfold OppositeReading
  rw [agree _ (s.side 0 (by decide)).1,agree _ (s.side 1 le_rfl).1,
    agree _ s.back_off.2.2,agree _ s.back_off.1]
  exact ⟨turned.left,turned.front,turned.back,turned.change⟩

end Strip

end
end FourColor.Augment.Local.Straight
