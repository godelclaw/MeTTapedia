import MettapediaFourColor.StraightPoleHookStart
import MettapediaFourColor.StraightPoleStairAt

/-!
# Consecutive marks from different pentagons

At a large hub, mark every spoke whose tip sees a pentagon with no large
neighbours. If two successive marks have distinct sources, the triangle
across the intervening edge has a large third vertex.
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Dual.Moment Port.Wheel.Parallel ExceptionalCoreCollision
open BentStrip Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y z a b c e t p q r s : W} [Fintype W]
  (geo : WheelGeometricDomain.Data R) (h : StripRules R)

include geo
omit [Fintype W] in
theorem mark_positions (high : 7 ≤ G.degree a) (hp : BareFive G p) (zp : G.Adj z p)
    (miss : ¬G.Adj t p) (u : RimAt R z ![x, b, c, a, t, y]) : x = p ∨ b = p := by
  have off : ¬G.Adj a p := fun l => hp.2 ⟨_, l.symm, high⟩
  obtain ⟨i, hi⟩ := u.covers zp
  fin_cases i
  · exact .inl hi
  · exact .inr hi
  · change c = p at hi
    exact (off (hi ▸ (u.edge geo.triangular 2 : G.Adj c a).symm)).elim
  · change a = p at hi
    have := hp.1
    rw [hi] at high
    omega
  · change t = p at hi
    exact (off (hi ▸ (u.edge geo.triangular 3 : G.Adj a t))).elim
  change y = p at hi
  exact (miss (hi ▸ (u.edge geo.triangular 4 : G.Adj t y))).elim

omit geo [Fintype W] in
theorem reverse_row (u : RimAt R z ![x, b, c, a, t, y]) :
    RimAt (Plate.reflect R) z ![y, t, a, c, b, x] := by
  have rev := Hook.reverse_six u 5
  have eq : (fun i : Fin 6 => (![x, b, c, a, t, y] : Fin 6 → W) (5-i)) = ![y, t, a, c, b, x] := by
    funext i; fin_cases i <;> rfl
  rwa [eq] at rev

include h
theorem outer_large (high : 7 ≤ G.degree a) (hp : BareFive G p) (hq : BareFive G q)
    (ne : p ≠ q) (zp : G.Adj z p) (tq : G.Adj t q)
    (u : RimAt R z ![x, b, c, a, t, y]) (v : RimAt R t ![y, z, a, e, r, s]) :
    7 ≤ G.degree y := by
  have dz := bare_hex geo h.cov hp.1 hp.2 zp.symm
  have dt := bare_hex geo h.cov hq.1 hq.2 tq.symm
  have tp : ¬G.Adj t p := fun l => h.alone ⟨hp, hq, ne, t, l.symm, tq.symm⟩
  have zq : ¬G.Adj z q := fun l => h.alone ⟨hp, hq, ne, z, zp.symm, l.symm⟩
  have left := mark_positions geo high hp zp tp u
  have right : s = q ∨ r = q :=
    mark_positions (Plate.reflect_geo geo) high hq tq zq (reverse_row v)
  have dy : G.degree y = 6 ∨ 7 ≤ G.degree y := by
    have := geo.minimum_degree y
    rcases left with eq|eq
    · subst x
      exact .inl (bare_hex geo h.cov hp.1 hp.2 (u.edge geo.triangular 5).symm)
    subst b
    have : G.degree y ≠ 5 := fun d =>
      h.stop hp d (u.dist.ne (show (1 : Fin 6) ≠ 5 by decide)) zp.symm
        (u.edge geo.triangular 0).symm (u.spoke 0) (u.spoke 5) (u.edge geo.triangular 5).symm
    omega
  rcases dy with dy|dy
  · exfalso
    rcases left with eq|eq
    · subst x
      rcases right with eq|eq
      · subst s
        exact h.alone ⟨hp, hq, ne, y, (u.edge geo.triangular 5).symm, v.edge geo.triangular 5⟩
      subst r
      have ds := bare_hex geo h.cov hq.1 hq.2 (v.edge geo.triangular 4 : G.Adj q s)
      obtain ⟨_, chart, _⟩ := Stair.supply (Plate.reflect_geo geo) (reverse_row v)
        (reverse_row u) hq.1 ds dt dy dz hp.1
      exact h.backShort chart
    subst b
    have dx := bare_hex geo h.cov hp.1 hp.2 (u.edge geo.triangular 0 : G.Adj x p).symm
    rcases right with eq|eq
    · subst s
      obtain ⟨_, chart, _⟩ := Stair.supply geo u v hp.1 dx dz dy dt hq.1
      exact h.short chart
    subst r
    have ds := bare_hex geo h.cov hq.1 hq.2 (v.edge geo.triangular 4 : G.Adj q s)
    obtain ⟨_, chart, _⟩ := Tip.supply geo u v hp.1 dx dz dy dt ds hq.1
    exact h.tip chart
  exact dy

theorem marked_pair (high : 7 ≤ G.degree a) (turn : Corner R a z t)
    (hp : BareFive G p) (hq : BareFive G q) (ne : p ≠ q)
    (zp : G.Adj z p) (tq : G.Adj t q) : JointAt G z ∧ JointAt G t := by
  have dz := bare_hex geo h.cov hp.1 hp.2 zp.symm
  have dt := bare_hex geo h.cov hq.1 hq.2 tq.symm
  have left := Corner.rotate _ geo.triangular turn
  obtain ⟨y, x, b, c, l⟩ := read_six geo dz left
  obtain ⟨e, r, s, f, m⟩ := read_six geo dt (Corner.rotate _ geo.triangular left)
  have eq : f = y := corner_right_unique (show Corner R t z f from m.order 5)
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular
      (show Corner R z y t from l.order 1)))
  subst f
  have u := l.add 3
  have v := m.add 5
  have lu : (fun i : Fin 6 => (![a, t, y, x, b, c] : Fin 6 → W) (i+3)) = ![x, b, c, a, t, y] := by
    funext i; fin_cases i <;> rfl
  have mv : (fun i : Fin 6 => (![z, a, e, r, s, y] : Fin 6 → W) (i+5)) = ![y, z, a, e, r, s] := by
    funext i; fin_cases i <;> rfl
  rw [lu] at u
  rw [mv] at v
  have dy := outer_large geo h high hp hq ne zp tq u v
  have ay : a ≠ y := l.dist.ne (show (0 : Fin 6) ≠ 2 by decide)
  exact ⟨⟨a, y, ay, l.spoke 0, high, l.spoke 2, dy⟩, ⟨a, y, ay, m.spoke 1, high, m.spoke 5, dy⟩⟩

end
end FourColor.Augment.Local.Straight.Surround
