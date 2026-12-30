import MettapediaFourColor.LocalPortDuplexAll

/-!
# A rectangle of proper fields cannot contain a third-direction diagonal
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Duplex
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore RimWord Port.Dual.Moment
variable {W : Type} {G H : SimpleGraph W} {x y i j : W} {p q r : W → Ink}
  {a b c d e f t : Ink} {z : Fin 6 → W} {S : Finset (W → Ink)}
  {w : Word 6}

/-- The diagonal has a third direction. At each vertex the four
values must coincide or exhaust the entire palette. -/
structure Rectangle (p q r s : W → Ink) (a b c : Ink) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  diagonal : Line p q c
  top : Line p r a
  bottom : Line q s a
  left : Line p s b
  right : Line q r b

variable {s : W → Ink}

theorem split (f : Line p q a) (g : Line p r b) (h : Line q r c)
    (u : a ≠ b) (v : a ≠ c) (k : p i ≠ q i) : p i ≠ r i ∧ q i ≠ r i := by
  have x := (f i).resolve_left k
  constructor
  · intro l
    have e := (h i).resolve_left (by rw [← l]; exact k.symm)
    have z : q i + a = p i := by rw [← x,add_comm (p i),add_comm _ a,finish]
    exact v (add_left_cancel (z.trans (l.trans e.symm)))
  intro l
  have e := (g i).resolve_left (by rw [← l]; exact k)
  exact u (add_left_cancel (x.trans (l.trans e.symm)))

namespace Rectangle
variable (h : Rectangle p q r s a b c)
include h

theorem all_names (k : p i ≠ q i) : Names (p i) (q i) (r i) (s i) := by
  obtain ⟨f,g⟩ := split h.diagonal h.top h.right h.ac.symm h.bc.symm k
  obtain ⟨l,m⟩ := split h.diagonal h.left h.bottom h.bc.symm h.ac.symm k
  have u := (h.top i).resolve_left f
  have v := (h.left i).resolve_left l
  exact ⟨k,f,l,g,m,fun e => h.ab (add_left_cancel (u.trans (e.trans v.symm)))⟩

theorem equal (k : p i = q i) : p i = r i ∧ p i = s i := by
  have y := h.bottom i
  have z := h.right i
  rw [← k] at y z
  constructor
  · by_contra v
    exact h.ab (add_left_cancel (((h.top i).resolve_left v).trans (z.resolve_left v).symm))
  by_contra v
  exact h.ab (add_left_cancel ((y.resolve_left v).trans ((h.left i).resolve_left v).symm))

theorem propagate (hp : Vertex.Proper H p) (hq : Vertex.Proper H q)
    (hr : Vertex.Proper H r) (hs : Vertex.Proper H s) (ij : H.Adj i j)
    (k : p i = q i) : p j = q j := by
  by_contra v
  obtain ⟨l,m⟩ := h.equal k
  rcases (h.all_names v).cover (p i) with f|f|f|f
  · exact hp ij f
  · exact hq ij (k.symm.trans f)
  · exact hr ij (l.symm.trans f)
  exact hs ij (m.symm.trans f)

theorem constant (hp : Vertex.Proper H p) (hq : Vertex.Proper H q)
    (hr : Vertex.Proper H r) (hs : Vertex.Proper H s) : Binary.Flat H (p+q) := by
  intro i j ij
  have e : p i = q i ↔ p j = q j :=
    ⟨h.propagate hp hq hr hs ij,h.propagate hp hq hr hs ij.symm⟩
  exact (show ∀ x y v w c : Ink, x = y ∨ x+c = y → v = w ∨ v+c = w →
      (x = y ↔ v = w) → x+y = v+w by decide +kernel) _ _ _ _ _ (h.diagonal i)
        (h.diagonal j) e

end Rectangle

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
