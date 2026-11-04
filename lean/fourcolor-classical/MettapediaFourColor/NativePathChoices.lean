import MettapediaFourColor.NativeCorridorFlanks
import MettapediaFourColor.PathChoiceComposition

/-!
# Whole-path native face choices

The two native face choices on each edge are coordinated along an actual
simple path. Every turn retains the same choice on the incoming edge as
the preceding turn. The geometric input excludes shortcut triangles at
internal vertices, as supplied by the minimum parity forest.
-/

namespace FourColor.NativePathChoices

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open NativeCorridorFlanks

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

def edge {u v : V} (p : G.Walk u v) (i : ℕ) (bound : i < p.length) : G.Dart :=
  ⟨(p.getVert i, p.getVert (i + 1)), p.adj_getVert_succ bound⟩

def Compatible (rotation : Data G) {u v : V} (p : G.Walk u v) (f : ℕ → Bool) : Prop :=
  ∀ i, ∀ h : i + 1 < p.length, Separated G rotation (p.getVert (i + 1))
    (endDirection G rotation (edge p i (by omega)) (f i))
    (startDirection G rotation (edge p (i + 1) h) (f (i + 1)))

theorem choose (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    {u v : V} (p : G.Walk u v) (path : p.IsPath)
    (noShortcut : ∀ i, i + 1 < p.length → ¬ G.Adj (p.getVert i) (p.getVert (i + 2)))
    (initial : Bool) : ∃ f : ℕ → Bool, f 0 = initial ∧ Compatible rotation p f := by
  let R (i : ℕ) (a b : Bool) := ∀ h : i + 1 < p.length,
    Separated G rotation (p.getVert (i + 1))
      (endDirection G rotation (edge p i (by omega)) a)
      (startDirection G rotation (edge p (i + 1) h) b)
  have step (i : ℕ) (_bound : i < p.length) (a : Bool) : ∃ b, R i a b := by
    by_cases h : i + 1 < p.length
    · have different : p.getVert i ≠ p.getVert (i + 2) := by
        intro same
        have eq := path.getVert_injOn (by simp; omega) (by simp; omega) same
        omega
      obtain ⟨b, safe⟩ := edge_choice G rotation sphere degrees
        (edge p i (by omega)) (edge p (i + 1) h) rfl different (noShortcut i h) a
      exact ⟨b, fun _ => safe⟩
    · exact ⟨false, fun impossible => False.elim (h impossible)⟩
  obtain ⟨f, first, works⟩ := PathChoiceComposition.choices p.length R step initial
  exact ⟨f, first, fun i bound => works i (by omega) bound⟩

end
end FourColor.NativePathChoices
