import MettapediaFourColor.LocalPortRollingFork

/-!
# Opposite approaches cannot both use a pair of hexagons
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
  {geo : WheelGeometricDomain.Data R} {t u v : Flag G}

open Current
namespace Flag

def flip (u : Flag G) : Flag G := ⟨u.y,u.x,u.z,u.xy.symm,u.yz,u.xz⟩

omit [Finite W] [G.LocallyFinite] in
theorem flip_injective {u v : Flag G} (h : u.flip = v.flip) : u = v :=
  congrArg flip h

omit [Finite W] in
theorem chain_enlarge {S T : W → Prop} (inc : ∀ i, S i → T i)
    {n : ℕ} {a b c} (path : Chain G S n a b c) : Chain G T n a b c := by
  induction path with
  | begin l r dx dy da db dc sx sy sa sb sc =>
    exact .begin l r dx dy da db dc (inc _ sx) (inc _ sy) (inc _ sa) (inc _ sb) (inc _ sc)
  | more _ t d s ih => exact .more ih t d (inc _ s)

omit [Finite W] in
theorem Tail.enlarge {S T : W → Prop} (inc : ∀ i, S i → T i)
    {a b c} (path : Tail G S a b c) : Tail G T a b c := by
  cases path with
  | first da db dc sa sb sc =>
    exact .first da db dc (inc _ sa) (inc _ sb) (inc _ sc)
  | second l dx da db dc sx sa sb sc =>
    exact .second l dx da db dc (inc _ sx) (inc _ sa) (inc _ sb) (inc _ sc)
  | long p => exact .long (chain_enlarge inc p)

theorem Walk.previous {S : W → Prop} (path : Walk geo t u) (l : t.Launch)
    (inc : ∀ i, visited geo t i → S i) (x : G.degree u.x = 6) :
    Tail G S (other G u.x u.y u.z) u.x u.y := by
  rcases path.last with rfl|⟨a,p,six,rfl⟩
  · have := l.1; omega
  rw [← (back geo a).2.2]
  exact (p.tail l.1 l.2.1 six).enlarge inc

theorem opposite {w : Flag G} (p : Walk geo t u) (l : t.Launch)
    (q : Walk geo w u.flip) (r : w.Launch) (x : G.degree u.x = 6) (y : G.degree u.y = 6)
    (pass : Passed) (plane : Plane R) (cuts : Slope.Disks R) (atlas : Triple.Atlas R) :
    Opportunity G (fun i => visited geo t i ∨ visited geo w i) := by
  have a := p.previous l (fun i h => Or.inl (b := visited geo w i) h) x
  have b := q.previous r (fun i h => Or.inr (a := visited geo t i) h) y
  change Tail G _ (other G u.y u.x u.z) u.y u.x at b
  have e : other G u.x u.y u.z = other G u.y u.x u.z := by
    let k : Flag G := ⟨u.z,u.x,u.y,u.xz.symm,u.yz.symm,u.xy⟩
    obtain ⟨_,h⟩ := k.extend geo
    exact (eq_other geo u.xy u.xz u.yz h.bd h.cd h.ne).symm.trans
      (eq_other geo u.xy.symm u.yz u.xz h.cd h.bd h.ne)
  rw [← e] at b
  exact fork pass plane cuts atlas x y a b

end Flag

end
end FourColor.Augment.Local.Port.Dual.Rolling
