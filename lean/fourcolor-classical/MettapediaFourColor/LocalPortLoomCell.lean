import MettapediaFourColor.LocalPortLoomShift

/-!
# The two triangles between consecutive pairs
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

abbrev Duo (W : Type) := W × W
abbrev Cell (W : Type) := Duo W × Duo W × Duo W

/-- The first coordinate sees the first pole. -/
def On (P X : Duo Ink) : Prop :=
  X.1 ≠ P.1 ∧ X.2 ≠ P.2 ∧ X.1 ≠ X.2

def Join (P X Y : Duo Ink) : Prop :=
  X.1 ≠ Y.1 ∧ X.2 ≠ Y.1 ∧ X.2 ≠ Y.2 ∧ On P Y

def Segment (P X : Duo Ink) (T : Cell Ink) : Prop :=
  Join P X T.1 ∧ Join P T.1 T.2.1 ∧ Join P T.2.1 T.2.2

def Along (s : Ink) (X Y : Duo Ink) : Prop :=
  Shift s X.1 Y.1 ∧ Shift s X.2 Y.2

def Across (s : Ink) (T U : Cell Ink) : Prop :=
  Along s T.1 U.1 ∧ Along s T.2.1 U.2.1 ∧ Along s T.2.2 U.2.2

structure Base (a b c d : Ink) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  ad : a ≠ d
  bd : b ≠ d
  cd : c ≠ d

def block (a b c : Ink) : Cell Ink := ((a, b), (c, a), (b, c))

variable {a b c d s : Ink} {P X Y : Duo Ink} {T : Cell Ink}

theorem Base.segment (h : Base a b c d) :
    Segment (d, d) (b, c) (block a b c) ∧ Join (d, d) (b, c) (a, b) := by
  have t : Join (d, d) (b, c) (a, b) := ⟨h.ab.symm, h.ac.symm, h.bc.symm, h.ad, h.bd, h.ab⟩
  exact ⟨⟨t,⟨h.ac, h.bc, h.ab.symm, h.cd, h.ad, h.ac.symm⟩,
    ⟨h.bc.symm, h.ab, h.ac, h.bd, h.cd, h.bc⟩⟩, t⟩

/-- Three steps have been inserted. The two far ends of the segment
carry the old first two colours after *every* legal phase, even
before we know that the new pole names agree. -/
theorem Base.six (h : Base a b c d) (nz : s ≠ 0)
    (r : Along s (d, d) P) (x : Along s (b, c) X)
    (u : Across s (block a b c) T) (o : On P X) (j : Segment P X T) :
    X = T.2.2 := by
  rcases u with ⟨u, v, w⟩
  rcases j with ⟨f, g, k⟩
  apply Prod.ext
  · have i := Shift.tips nz h.bc h.ab.symm h.ac.symm h.bd h.cd h.ad x.1 u.2 x.2 u.1
      o.2.2 f.1 f.2.2.1.symm f.2.2.2.2.2.symm
    have l := Shift.tips nz h.bc h.ab.symm h.ac.symm h.bd h.cd h.ad u.2 w.1 v.1 v.2
      g.2.1 g.2.2.1 k.1.symm k.2.1.symm
    exact Shift.pole x.1 w.1 r.1 o.1 k.2.2.2.1 (relay i l)
  · have i := Shift.tips nz h.ac.symm h.bc.symm h.ab h.cd h.ad h.bd x.2 v.1 u.1 u.2
      f.2.1 f.2.2.1 g.1.symm g.2.1.symm
    have l := Shift.tips nz h.ac.symm h.bc.symm h.ab h.cd h.ad h.bd v.1 w.2 v.2 w.1
      g.2.2.2.2.2 k.1 k.2.2.1.symm k.2.2.2.2.2.symm
    exact Shift.pole x.2 w.2 r.2 o.2.1 k.2.2.2.2.1 (relay i l)

end
end FourColor.Augment.Local.Port.Vertex.Loom
