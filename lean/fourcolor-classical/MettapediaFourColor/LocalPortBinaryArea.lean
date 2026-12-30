import MettapediaFourColor.LocalPortBinaryLinear

/-!
# A bilinear obstruction to putting all the edge types on one disk
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

namespace Ledger

variable {ι α : Type} {s : Labels H ι} {d : ι → α → F2}
  {u : W → α → F2} {k : ℕ} [NeZero k] {z : Fin k → W}

theorem flip {x y t : α → F2} (e : x + y = t) : y = x + t := by
  rw [← e]
  funext a
  exact (show ∀ x y : F2, y = x+(x+y) by decide +kernel) _ _

/-- Each triangle must pay exactly its three edge charges. Only vectors
that label actual sides need to have zero diagonal. -/
structure Test (s : Labels H ι) (d : ι → α → F2) where
  B : (α → F2) → (α → F2) → F2
  fee : ι → F2
  left : ∀ a b c, B (a+b) c = B a c + B b c
  right : ∀ a b c, B a (b+c) = B a b + B a c
  diag : ∀ t, B (d t) (d t) = 0
  face : ∀ ⦃i j l⦄, H.Adj i j → H.Adj j l → H.Adj l i →
    B (d (s.edge i j)) (d (s.edge j l)) =
      fee (s.edge i j) + fee (s.edge j l) + fee (s.edge l i)

def Test.mark (t : Test s d) (u : W → α → F2) (i j : W) :=
  t.B (u i) (d (s.edge i j)) + t.fee (s.edge i j)

theorem Test.swap (t : Test s d) (r : Reads s d u)
    {i j : W} (e : H.Adj i j) : t.mark u i j = t.mark u j i := by
  unfold mark
  rw [s.swap j i,flip (r e),t.left,t.diag,add_zero]

theorem Test.flat (t : Test s d) (r : Reads s d u) :
    Contour.Flat H (t.mark u) := by
  intro i j l a b c
  rw [t.swap r c]
  have add : d (s.edge i l) = d (s.edge i j) + d (s.edge j l) := by
    rw [← r c.symm,← r a,← r b]
    funext x
    exact (show ∀ a b c : F2, a+c = a+b+(b+c) by decide +kernel) _ _ _
  have f := t.face a b c
  rw [s.swap l i] at f
  unfold mark
  rw [add,t.right,flip (r a),t.left,f]
  exact (show ∀ x y a b c : F2,
    x+a + (y+(a+b+c)+b + (x+y+c)) = 0 by decide +kernel) _ _ _ _ _

theorem Reads.translate (r : Reads s d u) (v : α → F2) :
    Reads s d (fun i => u i + v) := by
  intro i j e
  rw [← r e]
  funext x
  exact (show ∀ a b v : F2, a+v+(b+v) = a+b by decide +kernel) _ _ _

theorem Laws.trace_rim (law : Laws s d) (int : Contour.Integrates H)
    (rim : ∀ i, H.Adj (z i) (z (i + 1))) {v : Fin k → α → F2}
    (walk : ∀ i, v i + v (i + 1) = d (s.edge (z i) (z (i + 1)))) :
    ∃ u, Reads s d u ∧ ∀ i, u (z i) = v i := by
  obtain ⟨u,h⟩ := law.lift int
  have g := h.translate (u (z 0) + v 0)
  refine ⟨_,g,Trail.around ?_ ?_⟩
  · exact (flip (rfl : u (z 0) + v 0 = _)).symm
  intro i ih
  exact (flip (g (rim i))).trans ((congrArg (· + _) ih).trans (flip (walk i)).symm)

/-- Test the rim without guessing a single interior vector. -/
theorem Test.area (t : Test s d) (law : Laws s d) (int : Contour.Integrates H)
    (rim : ∀ i, H.Adj (z i) (z (i + 1))) {v : Fin k → α → F2}
    (walk : ∀ i, v i + v (i + 1) = d (s.edge (z i) (z (i + 1)))) :
    ∑ i, (t.B (v i) (d (s.edge (z i) (z (i + 1)))) + t.fee (s.edge (z i) (z (i + 1)))) = 0 := by
  obtain ⟨u,h,r⟩ := law.trace_rim int rim walk
  simpa only [mark,r] using close int rim (fun _ _ => t.swap h) (t.flat h)

end Ledger

end
end FourColor.Augment.Local.Port.Vertex.Binary
