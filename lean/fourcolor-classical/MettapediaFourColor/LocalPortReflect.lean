import MettapediaFourColor.LocalPortShores

/-!
# Exact return of a pair of boundary components

Every test that is constant across links within one binary layer
gives the same reading on the two ends facing that layer. In particular
the return has the opposite orientation. A test for membership in a
chosen component identifies the actual component on either shore.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

variable {k : ℕ} [NeZero k] {S : V → Prop} {d : Fin k → G.Dart} {i j : Fin k}

namespace PortRing

open RimWord
include sphere in
theorem reflect (g : Geometry G) (b : PortRing D S d) {a : Ink} (ne : i ≠ j)
    (sep : Separates (Outside D S) p a (left D ∘ d) i j) (f : Face D → F2)
    (flat : ∀ ⦃u v⦄, (Outside D S).Adj u v → bit a (p u) = bit a (p v) → f u = f v) :
    f (left D (d i)) = f (left D (d (j+1))) ∧
    f (left D (d (i+1))) = f (left D (d j)) := by
  obtain ⟨t,agree,positions⟩ := sep
  let c (u : Face D) : Ink := (f u,t u)
  have both := field_pair sphere b (p := c) g ne (bit a ∘ p)
    (fun _ _ e h => Prod.ext (flat e h) (agree e h))
    (shore_jumps ne (t := t ∘ left D ∘ d) positions)
  have ⟨u,v⟩ := shore_sides ne (t := t ∘ left D ∘ d) positions
  have diff := (shore_jumps ne (t := t ∘ left D ∘ d) positions i).mpr (.inl rfl)
  exact (show ∀ x y r s : Ink, tag x y = tag r s → x.2 = s.2 → y.2 = r.2 → x.2 ≠ y.2 →
    x.1 = s.1 ∧ y.1 = r.1 by decide +kernel) _ _ _ _ both u v diff

end PortRing

section

open RimWord

variable {W : Type} {H : SimpleGraph W} {c : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {i j : Fin k}

structure PlanarCuts (H : SimpleGraph W) (z : Fin k → W) : Prop where
  rim : ∀ i, H.Adj (z i) (z (i+1))
  divides : Divides H z
  reflect : ∀ {p : W → Ink} {a : Ink} {i j}, i ≠ j → Separates H p a z i j →
    ∀ f : W → F2, (∀ ⦃u v⦄, H.Adj u v → bit a (p u) = bit a (p v) → f u = f v) →
      f (z i) = f (z (j+1)) ∧ f (z (i+1)) = f (z j)

include sphere in
theorem PortRing.planar (g : Geometry G) (b : PortRing D S d) :
    PlanarCuts (Outside D S) (left D ∘ d) := by
  refine ⟨?_,b.divides sphere g,fun ne sep => PortRing.reflect sphere g b ne sep⟩
  intro i
  simp only [Function.comp_apply,← b.order]
  exact outside_link sphere (fun t => b.tip i t.2)

namespace PlanarCuts
variable (disk : PlanarCuts H z)
include disk

theorem facing (ne : i ≠ j) (sep : Separates H c a z i j) :
    bit a (c (z i)) = bit a (c (z (j+1))) ∧ bit a (c (z (i+1))) = bit a (c (z j)) :=
  disk.reflect ne sep (bit a ∘ c) fun _ _ _ t => t

theorem strands (ok : Vertex.Proper H c) (nz : a ≠ 0)
    (ne : i ≠ j) (sep : Separates H c a z i j) :
    (Vertex.chains H c a).Reachable (z i) (z (j+1)) ∧
    (Vertex.chains H c a).Reachable (z (i+1)) (z j) := by
  let K := Vertex.chains H c a
  let f (x y) : F2 := if K.Reachable x y then 1 else 0
  have tag (x : W) := disk.reflect ne sep (f x) (by
    intro u v e same
    have link : K.Adj u v := ⟨e,(show ∀ a y z : Ink, a ≠ 0 → y ≠ z → bit a y = bit a z →
      y + z = a by decide +kernel) _ _ _ nz (ok e) same⟩
    have reach : K.Reachable x u ↔ K.Reachable x v :=
      ⟨fun h => h.trans link.reachable,fun h => h.trans link.symm.reachable⟩
    simp only [f,reach])
  have yes (x y) (eq : f x x = f x y) : K.Reachable x y := by
    by_contra no
    rw [show f x x = 1 from ite_eq_left (show K.Reachable x x from .refl _),
      show f x y = 0 from ite_eq_right no] at eq
    exact one_ne_zero eq
  exact ⟨yes _ _ (tag _).1,yes _ _ (tag _).2⟩

end PlanarCuts
end

end
end FourColor.Augment.Local.Port.Dual
