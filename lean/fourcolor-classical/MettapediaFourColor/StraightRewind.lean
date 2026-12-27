import MettapediaFourColor.StraightFiveMoves
import MettapediaFourColor.LocalPortMomentClass

/-!
# Recovering the initial field from a five-switch return
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {H : SimpleGraph V} {p q : V → Ink} {d : Ink}

namespace Window
variable {s : Window H}

variable {c : Names}
open Names

private theorem undo (ok : Vertex.Proper H p) (x : V) :
    Vertex.flip H (Vertex.flip H p d x) d x = p := by
  have eq : Vertex.chains H (Vertex.flip H p d x) d = Vertex.chains H p d :=
    perform_graph ok [x]
  funext i
  simp only [Vertex.flip,eq]
  split <;> simp [add_assoc]

def rewind (s : Window H) (c : Names) (p : V → Ink) :=
  let q := Vertex.flip H p (c 0+c 2) s.v
  let f := Vertex.flip H q (c 1+c 0) s.z
  let g := Vertex.flip H f (c 1+c 3) s.b
  let h := Vertex.flip H g (c 2+c 3) s.w
  Vertex.flip H h (c 0+c 2) s.v

theorem rewind_pass (s : Window H) (c : Names) (ok : Vertex.Proper H p) :
    s.rewind c (s.pass c p) = p := by
  have a : Vertex.Proper H (Vertex.flip H p (c 0+c 2) s.v) := Vertex.flip_proper ok
  have b := Vertex.flip_proper (a := c 2+c 3) (r := s.w) a
  have f := Vertex.flip_proper (a := c 1+c 3) (r := s.b) b
  have g := Vertex.flip_proper (a := c 1+c 0) (r := s.z) f
  simp only [rewind,pass,undo g,undo f,undo b,undo a,undo ok]

def Names.other (c : Names) : Names where
  toFun i := c (![0,3,2,1] i)
  inj' := by
    intro x y h
    exact (show Function.Injective ![(0 : Fin 4),3,2,1] from
      fun x y => (show ∀ x y, ![(0 : Fin 4),3,2,1] x = ![0,3,2,1] y → x = y
        by decide) x y) (c.injective h)

@[simp] theorem Names.other_other (c : Names) : c.other.other = c := by
  apply Function.Embedding.ext
  intro i
  fin_cases i <;> rfl

theorem reading (r : s.Row p c 0 2 3 2 0 2 3) : s.mirror.Row p c.other 0 2 1 2 0 1 2 :=
  ⟨r.right,r.next,r.back,r.front,r.left,r.top,r.base⟩

end Window

end
end FourColor.Augment.Local.Straight
