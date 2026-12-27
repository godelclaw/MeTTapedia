import MettapediaFourColor.StraightTriangle
import MettapediaFourColor.LocalPortRegionFamily

/-!
# One disjoint star for every cross-section of a strip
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

/-- The stations are numbered from zero through n. Zero has
two back neighbours and the next n stations have the indicated
two side rails. The two sides need not be separate graphs. -/
structure Strip (G : SimpleGraph V) (n : ℕ) where
  c : ℕ → V
  l : ℕ → V
  r : ℕ → V
  z : V
  w : V
  last : V
  left : ∀ i ≤ n, G.Adj (c i) (l i)
  right : ∀ i ≤ n, G.Adj (c i) (r i)
  rail : ∀ i < n, G.Adj (l i) (l (i + 1)) ∨ G.Adj (l i) (r (i + 1))
  gap : ∀ i ≤ n, ¬ G.Adj (l i) (r i)
  unique : ∀ i ≤ n, ∀ j ≤ n, ∀ v, (v = c i ∨ v = l i ∨ v = r i) →
    (v = c j ∨ v = l j ∨ v = r j) → i = j
  outer : ∀ i ≤ n, c i ≠ z ∧ c i ≠ w ∧ c i ≠ last
  loose : ∀ i ≤ n, last ≠ l i ∧ last ≠ r i
  back : ∀ y, G.Adj (c 0) y →
    y = c 1 ∨ y = l 0 ∨ y = r 0 ∨ y = z ∨ y = w
  step : ∀ i < n, ∀ y, G.Adj (c (i + 1)) y →
    y = c i ∨ y = l i ∨ y = r i ∨ y = l (i + 1) ∨ y = r (i + 1) ∨
      (i + 1 < n ∧ y = c (i + 2)) ∨ (i + 1 = n ∧ y = last)

namespace Strip
variable (s : Strip G n)

def cell (i : Fin (n + 1)) : Set V := {v | v = s.c i ∨ v = s.l i ∨ v = s.r i}

theorem unique_cell {i j : Fin (n + 1)} {v : V}
    (m : v ∈ s.cell i) (k : v ∈ s.cell j) : i = j :=
  Fin.ext (s.unique i (by omega) j (by omega) _ m k)

theorem patch (i : Fin (n + 1)) : Region.Patch G (s.c i) (s.cell i) := by
  have inside (v) (m : v ∈ s.cell i) : v ∈ Wheel.core G (s.c i) := by
    rcases m with e|e|e
    · exact .inl e
    · exact .inr (e.symm ▸ s.left i (by omega))
    exact .inr (e.symm ▸ s.right i (by omega))
  exact ⟨.inl rfl,fun _ m h => (h (inside _ m)).elim,fun _ m h => (h (inside _ m)).elim⟩

theorem last_free (i : Fin (n + 1)) : s.last ∉ s.cell i := by
  rintro (e|e|e)
  · exact (s.outer i (by omega)).2.2 e.symm
  · exact (s.loose i (by omega)).1 e
  exact (s.loose i (by omega)).2 e

variable [Finite V] [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (con : G.Connected)

include geo con in
theorem disks : Region.Regions G s.cell :=
  ⟨fun _ _ _ a b => s.unique_cell a b,fun i => (s.patch i).connected,
    fun i => (s.patch i).complement geo con⟩

include geo con in
theorem paint (small : Region.Supply G) : ∃ f, Region.Paints G s.cell f :=
  Region.family (s.disks geo con) geo con
    ⟨(s.c 0,s.l 0),s.left 0 (Nat.zero_le n)⟩ (i := 0)
    (.inl rfl) (.inr (.inl rfl)) small

end Strip

end
end FourColor.Augment.Local.Straight
