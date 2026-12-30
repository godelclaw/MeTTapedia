import MettapediaFourColor.LocalPortBinaryRail

/-!
# Every physical triangle colours the entire graph of compatible labels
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

variable {ι : Type} {A : ι → W → F2} {i j l : W}

/-- The induced side labels can be evaluated on any set of binary witnesses. -/
def sides (H : SimpleGraph W) (A : ι → W → F2) : Labels H (Set ι) where
  edge i j := {t | A t i = A t j}
  swap _ _ := Set.ext fun _ => eq_comm

def partition (r s t : Set ι) : Prop :=
  ∀ x, (x ∈ r ∧ x ∉ s ∧ x ∉ t) ∨ (x ∈ s ∧ x ∉ t ∧ x ∉ r) ∨ (x ∈ t ∧ x ∉ r ∧ x ∉ s)

def Independent (H : SimpleGraph W) (A : ι → W → F2) (r : Set ι) :=
  ∀ ⦃x y⦄, Fits H (A x) (A y) → x ∈ r → y ∉ r

def Face (H : SimpleGraph W) (A : ι → W → F2) (r s t : Set ι) : Prop :=
  partition r s t ∧ Independent H A r ∧ Independent H A s ∧ Independent H A t

theorem independent (A : ι → W → F2) (e : H.Adj i j) :
    Independent H A ((sides H A).edge i j) :=
  fun _ _ f => f e

theorem face (live : ∀ t, ∃ Y, Fits H (A t) Y)
    (e : H.Adj i j) (f : H.Adj j l) (g : H.Adj l i) :
    Face H A ((sides H A).edge i j) ((sides H A).edge j l) ((sides H A).edge l i) := by
  refine ⟨?_,independent A e,independent A f,independent A g⟩
  intro t
  obtain ⟨Y,h⟩ := live t
  have v := (distinct h e f g).1
  exact (show ∀ x y z : F2, (x+y,y+z) ≠ (0 : Ink) →
    (x = y ∧ y ≠ z ∧ z ≠ x) ∨ (y = z ∧ z ≠ x ∧ x ≠ y) ∨
    (z = x ∧ x ≠ y ∧ y ≠ z) by decide +kernel) _ _ _ v

theorem on_edge (t : Triangles H) (e : H.Adj i j) {x y w : ι}
    (xy : Fits H (A x) (A y)) (yw : Fits H (A y) (A w)) (wx : Fits H (A w) (A x)) :
    let r := (sides H A).edge i j
    (x ∈ r ∧ y ∉ r ∧ w ∉ r) ∨ (y ∈ r ∧ w ∉ r ∧ x ∉ r) ∨
      (w ∈ r ∧ x ∉ r ∧ y ∉ r) := by
  rcases triple t xy yw wx e with h | h | h
  · exact .inl ⟨h,xy e h,wx.symm e h⟩
  · exact .inr (.inl ⟨h,yw e h,xy.symm e h⟩)
  · exact .inr (.inr ⟨h,wx e h,yw.symm e h⟩)

theorem laws {α : Type} {d : Set ι → α → F2}
    (live : ∀ t, ∃ Y, Fits H (A t) Y)
    (rule : ∀ r s t, Face H A r s t → d r + (d s + d t) = 0) :
    Laws (sides H A) d := fun _ _ _ e f g => rule _ _ _ (face live e f g)

variable {k : ℕ} {z : Fin k → W}

/-- A common reading of the whole complement at a physical triangle
touching a given port. Only the absence of an invisible return is needed. -/
theorem corner {u : Fin k} (e : H.Adj (z u) i) (live : ∀ x, ∃ Y, Fits H (A x) Y)
    (once : ∀ x Y, Fits H (A x) Y → ¬ Repeated H z (A x) Y) (x : ι) :
    ∃ j, A x i = A x (z j) ∧
      ∃ b : F2, ∀ y, Fits H (A x) (A y) → A y i = A y (z j) + b := by
  obtain ⟨Y,g⟩ := live x
  obtain ⟨j,u,h⟩ := g.joint ⟨u,e.symm.reachable⟩ (once x Y g)
  refine ⟨j,u,Y i + Y (z j),fun y f => ?_⟩
  exact (show ∀ r s t v : F2, r+s = t+v → s = v+(r+t) by decide +kernel)
    _ _ _ _ (h _ f)

end Ledger

end
end FourColor.Augment.Local.Port.Vertex.Binary
