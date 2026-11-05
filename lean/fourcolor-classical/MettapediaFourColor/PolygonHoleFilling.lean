import MettapediaFourColor.PolygonHolePeeling
import MettapediaFourColor.FanHoleReconstruction

/-!
# Native polygon fillings with complete witness reconstruction

Ear flips followed by a pentagonal fan give one structural filling law
for arbitrary hole degree. All original edges away from the hub remain;
the output loses exactly six darts. The parity formula accumulates the
actual joint corner changes, rather than selecting independent boundary
possibilities.
-/

namespace FourColor.PolygonHole

open Mettapedia.GraphTheory.FourColor EulerianSphere TriangularFlip
open GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {V : Type u} {E : Type v}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {R : RotationSystem.{u, v, w} V E} {geometry : Geometry R} {hub : V}

def Program.toggle : {R : RotationSystem.{u, v, w} V E} →
    {geometry : Geometry R} → {hub : V} → Program R geometry hub → V → ℕ
  | _, _, _, .finish .., _ => 0
  | R, _, _, .ear d _ _ _ next, x =>
    (if corner R d 0 = x then 1 else 0) + (if corner R d 1 = x then 1 else 0) +
    (if corner R d 2 = x then 1 else 0) + (if corner R d 3 = x then 1 else 0) + next.toggle x

theorem Program.parity (p : Program R geometry hub) (x : V) :
    degree p.result x % 2 = (degree R x + p.toggle x) % 2 := by
  induction p with
  | finish _ _ _ _ => simp [Program.result, Program.toggle]
  | @ear R geometry hub d atHub simple large next ih =>
    have step := degree_parity R d geometry (supplied_corners R d geometry simple (by omega)) x
    change degree (earMap R geometry d simple large) x % 2 = _ at step
    change degree next.result x % 2 = (degree R x + (_ + next.toggle x)) % 2
    omega

theorem Program.preserved (p : Program R geometry hub) {x y : V}
    (hx : x ≠ hub) (hy : y ≠ hub) (edge : (rotationPrimalGraph R).Adj x y) :
    (rotationPrimalGraph p.result).Adj x y := by
  induction p with
  | finish _ _ _ _ => exact edge
  | @ear R geometry hub d atHub simple large next ih =>
    apply ih hx hy
    obtain ⟨a,src,dst⟩ := edge
    have forward : a ≠ d := fun same => hx (src.symm.trans ((congrArg R.vertOf same).trans atHub))
    have backward : a ≠ R.alpha d := by
      intro same
      apply hy
      have h := congrArg (fun a => R.vertOf (R.alpha a)) same
      rw [R.alpha_involutive] at h
      exact dst.symm.trans (h.trans atHub)
    have kept := retained_edge R d geometry
      (supplied_corners R d geometry simple (by omega)) a forward backward
    change (rotationPrimalGraph (earMap R geometry d simple large)).Adj
      (R.vertOf a) (R.vertOf (R.alpha a)) at kept
    simpa only [src,dst] using kept

/-- The terminal pentagon is derived from the ear program. -/
def Program.site (p : Program R geometry hub) : FanHoleSite.Site p.result where
  hexagon := false
  dart := p.root
  arity := by rw [p.root_hub]; exact p.pentagon
  boundary := fan_boundary p.result p.root p.sphere (Or.inl rfl)
    (by rw [p.root_hub]; exact p.pentagon) (by rw [p.root_hub]; exact p.simple)

abbrev Program.Vertex (p : Program R geometry hub) := p.site.Vertex
abbrev Program.Edge (p : Program R geometry hub) := p.site.Edge
abbrev Program.fill (p : Program R geometry hub) := p.site.fill p.sphere

theorem Program.fill_spherical (p : Program R geometry hub) : Geometry p.fill :=
  p.site.sphere p.sphere

theorem Program.fill_darts (p : Program R geometry hub) :
    Fintype.card p.fill.D + 6 = Fintype.card R.D := by
  have step := FanHoleStar.filled_dart_count p.result p.root p.sphere
    p.site.arity p.site.allowed p.site.boundary
  exact step.trans p.darts

def Program.contribution (p : Program R geometry hub) (x : V) : ℕ :=
  p.toggle x + p.site.contribution x

theorem Program.fill_parity (p : Program R geometry hub) (x : p.Vertex) :
    degree p.fill x % 2 = (degree R x.val + p.contribution x.val) % 2 := by
  have step := p.site.parity p.sphere x
  have before := p.parity x.val
  change degree p.fill x % 2 = (degree p.result x.val + p.site.contribution x.val) % 2 at step
  change degree p.fill x % 2 = (degree R x.val + (p.toggle x.val + p.site.contribution x.val)) % 2
  omega

theorem Program.fill_preserved (p : Program R geometry hub) {x y : V}
    (hx : x ≠ hub) (hy : y ≠ hub) (edge : (rotationPrimalGraph R).Adj x y) :
    (rotationPrimalGraph p.fill).Adj
      (FanHoleStar.vertexLabel (n := 5) p.result p.root x)
      (FanHoleStar.vertexLabel (n := 5) p.result p.root y) := by
  apply FanHoleStar.edge_preserved_away p.result p.root p.sphere
    p.site.arity p.site.allowed p.site.boundary
  · simpa only [p.root_hub] using hx
  · simpa only [p.root_hub] using hy
  · exact p.preserved hx hy edge

def Program.retainedColouring (p : Program R geometry hub)
    (C : (rotationPrimalGraph p.fill).Coloring (Fin 3)) :
    ((rotationPrimalGraph R).induce (({hub} : Set V)ᶜ)).Coloring (Fin 3) := by
  refine .mk (fun x => C (FanHoleStar.vertexLabel (n := 5) p.result p.root x.val)) ?_
  intro x y edge
  exact C.valid (p.fill_preserved x.property y.property edge)

/-- One complete smaller colouring supplies all shared boundary values. -/
def Program.reconstruct (p : Program R geometry hub)
    (C : (rotationPrimalGraph p.fill).Coloring (Fin 3)) :
    (rotationPrimalGraph R).Coloring (Fin 4) :=
  IndependentThreeColourExtension.reconstruct (rotationPrimalGraph R) {hub}
    (by intro x hx y hy; simp only [Set.mem_singleton_iff] at hx hy; subst x; subst y; simp)
    (p.retainedColouring C)

theorem Program.four_colourable (p : Program R geometry hub)
    (cancel : ∀ x : V, x ≠ hub → (degree R x + p.contribution x) % 2 = 0) :
    (rotationPrimalGraph R).Colorable 4 := by
  have even : EvenDegrees p.fill := by
    intro x
    apply Nat.even_iff.mpr
    rw [p.fill_parity]
    apply cancel x.val
    have kept : x.val ≠ p.result.vertOf p.root := x.property
    simpa only [p.root_hub] using kept
  obtain ⟨C⟩ := EulerianColouring.three_colourable p.fill p.fill_spherical even
  exact ⟨p.reconstruct C⟩

end
end FourColor.PolygonHole
