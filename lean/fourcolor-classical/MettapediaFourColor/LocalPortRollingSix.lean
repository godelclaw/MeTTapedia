import MettapediaFourColor.LocalPortRollingTile

/-!
# Recovering every incident edge and the names of the four forward exits
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {a b c d x y : W}

theorem chart_named {Q : Plate} {z : Q.Label → W} {i : Q.Cell} {j : Q.Site}
    (geo : WheelGeometricDomain.Data R) (h : Q.Chart R z) (room : Q.Boundary)
    (link : Q.AtCell i (Q.rim j)) :
    Named (layout Q) (z ∘ Q.rim) (z ∘ Q.base) i (.inl j) := by
  intro s edge eq
  cases s with
  | inr l => exact ((chart_real geo h room).away l j eq).elim
  | inl l =>
    have u : Q.AtCell i (Q.rim l) := by
      rcases edge with (⟨k,e,p⟩|⟨k,e,p⟩)|(⟨k,e,p⟩|⟨k,e,p⟩)
      · cases e
        exact p
      · cases e
      · cases e
      · cases e
        exact p
    have same : Q.rim l = Q.rim j := by
      by_contra ne
      exact h.different geo u link ne eq
    exact congrArg Sum.inl (Fin.ext (Nat.add_left_cancel (congrArg Fin.val same)))

def star (G : SimpleGraph W) (a b c : W) := window G ![a, b, c]

def out (G : SimpleGraph W) (a b c : W) := surround G a b c

structure Six (G : SimpleGraph W) (a b c : W) : Prop where
  patch : Real (layout tile) (star G a b c).graph G (out G a b c) ![a, b, c]
  names : ∀ i j, tile.AtCell i (tile.rim j) →
    Named (layout tile) (out G a b c) ![a, b, c] i (.inl j)
  adjacent : ∀ u, G.Adj c u → u = a ∨ u = b ∨
    u = out G a b c 0 ∨ u = out G a b c 1 ∨ u = out G a b c 2 ∨ u = out G a b c 8

theorem six_chart {z : tile.Label → W} (geo : WheelGeometricDomain.Data R)
    (ch : tile.Chart R z) (fixed : z ∘ tile.base = ![a, b, c]) : Six G a b c := by
  have rim := tile_rim geo (.inl ch) fixed
  have eq : z ∘ tile.rim = out G a b c := rim
  have f := chart_real geo ch tile_ready.room
  change Real (layout tile) (remove G (z ∘ tile.base)) G (z ∘ tile.rim) (z ∘ tile.base) at f
  rw [fixed,eq] at f
  refine ⟨f,fun i j link => ?_,fun u adj => ?_⟩
  · have name := chart_named geo ch tile_ready.room link
    rw [fixed,eq] at name
    exact name
  have hc : z (tile.base 2) = c := congrFun fixed 2
  obtain ⟨i,rfl⟩ := ch.cover geo (c := 2) (hc.symm ▸ adj)
  rw [← eq, ← show z (tile.base 0) = a from congrFun fixed 0,
    ← show z (tile.base 1) = b from congrFun fixed 1]
  change Fin 6 at i
  fin_cases i
  · exact .inl rfl
  · exact .inr (.inr (.inr (.inr (.inl rfl))))
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inr (.inr rfl))))
  exact .inr (.inl rfl)

theorem six (geo : WheelGeometricDomain.Data R)
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (da : G.degree a = 6) (db : G.degree b = 6) (dc : G.degree c = 6) :
    Six G a b c := by
  obtain ⟨_,ch|ch,fixed⟩ := tile_native geo ab ac bc da db dc
  · exact six_chart geo ch fixed
  exact six_chart (reflect_geo geo) ch fixed

end
end FourColor.Augment.Local.Port.Dual.Rolling
