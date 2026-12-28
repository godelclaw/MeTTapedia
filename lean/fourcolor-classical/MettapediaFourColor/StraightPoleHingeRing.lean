import MettapediaFourColor.StraightPoleHingeCharts
import MettapediaFourColor.StraightPoleLeafSpan
import MettapediaFourColor.LocalPortMomentDistinct

/-!
# One bonus on a triangle, paid along its free edge

A pentagon can claim a bonus if it lies on a triangle of pentagons
and none of its adjacent pentagons has three pentagonal neighbours.
We ask explicitly that every pentagonal neighbour lie on such a
triangle with it. These tests are intrinsic to the graph.
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t : W}

structure Badge (G : SimpleGraph W) [G.LocallyFinite] (p : W) : Prop where
  clean : Clean G p
  tri : LeafPay.Triangle G p
  pair : ∀ ⦃x⦄, G.Adj p x → G.degree x = 5 → Bump G p x ∧ (atFives G x).card ≤ 2

theorem third (px : G.Adj p x) (py : G.Adj p y) (dx : G.degree x = 5)
    (dy : G.degree y = 5) (ne : x ≠ y) (bound : (atFives G p).card ≤ 2)
    (pz : G.Adj p z) (dz : G.degree z = 5) : z = x ∨ z = y := by
  classical
  have sub : ({x, y} : Finset W) ⊆ atFives G p := by
    simp [Finset.insert_subset_iff, mem_atFives, px, py, dx, dy]
  have eq := Finset.eq_of_subset_of_card_le sub (by simpa [ne] using bound)
  have hz : z ∈ atFives G p := mem_atFives.mpr ⟨pz, dz⟩
  simpa [← eq] using hz

theorem end_free (xy : G.Adj x y) (yz : G.Adj y z) (dx : G.degree x = 5)
    (dy : G.degree y = 5) (dz : G.degree z = 5) (ne : x ≠ z) (off : ¬ G.Adj x z) :
    ¬ Badge G x := by
  intro b
  obtain ⟨⟨t, xt, yt, dt⟩, small⟩ := b.pair xy dy
  exact (third xy.symm yz dx dz ne small yt dt).elim xt.ne.symm (fun e => off (e ▸ xt))

def invoice (G : SimpleGraph W) [G.LocallyFinite] (p h : W) :=
  if G.degree p = 5 ∧ G.degree h = 7 then
    if Double G p h then 4 else if Bump G p h then 3 else if Badge G p then 4 else 2
  else 0

def arm (G : SimpleGraph W) [G.LocallyFinite] (x : W) : ℕ := if G.degree x = 5 then 1 else 0

def extra (G : SimpleGraph W) [G.LocallyFinite] (p : W) : ℕ := if Badge G p then 2 else 0

theorem extra_le : extra G p ≤ 2 := by
  unfold extra
  split <;> decide

variable [Finite W]
include geo

theorem flaps (ph : G.Adj p h) (px : G.Adj p x) (hx : G.Adj h x)
    (py : G.Adj p y) (hy : G.Adj h y) (ne : x ≠ y) :
    (Bump G p h ↔ G.degree x = 5 ∨ G.degree y = 5) ∧
    (Double G p h ↔ G.degree x = 5 ∧ G.degree y = 5) := by
  let _ := Fintype.ofFinite W
  have read {z} := two_facets geo ph px hx py hy ne (p := z)
  constructor
  · constructor
    · rintro ⟨z, pz, hz, dz⟩
      rcases read pz hz with rfl | rfl
      · exact .inl dz
      exact .inr dz
    rintro (dx | dy)
    · exact ⟨x, px, hx, dx⟩
    exact ⟨y, py, hy, dy⟩
  constructor
  · rintro ⟨u, v, pu, hu, pv, hv, d, du, dv⟩
    rcases read pu hu with rfl | rfl <;> rcases read pv hv with rfl | rfl <;>
      first | exact (d rfl).elim | exact ⟨du, dv⟩ | exact ⟨dv, du⟩
  exact fun e => ⟨x, y, px, hx, py, hy, ne, e.1, e.2⟩

theorem fee (ph : G.Adj p h) (px : G.Adj p x) (hx : G.Adj h x)
    (py : G.Adj p y) (hy : G.Adj h y) (ne : x ≠ y) (dp : G.degree p = 5)
    (dh : G.degree h = 7) :
    invoice G p h = 2 + arm G x + arm G y +
      (if G.degree x = 5 ∨ G.degree y = 5 then 0 else extra G p) := by
  obtain ⟨one, two⟩ := flaps geo ph px hx py hy ne
  simp only [invoice, dp, dh, and_self, ↓reduceIte, one, two]
  by_cases dx : G.degree x = 5 <;> by_cases dy : G.degree y = 5 <;>
    by_cases b : Badge G p <;> simp [arm, extra, dx, dy, b]

/-- At the free edge the two pentagons of the triangle occupy the
two remaining slots. Both consecutive gaps therefore see an arm. -/
theorem tips (dp : G.degree p = 5) (dh : G.degree h = 7)
    (badge : Badge G p) (left : Corner R h p a) (right : Corner R h d p)
    (na : G.degree a ≠ 5) (nd : G.degree d ≠ 5) :
    (G.degree a = 7 ∧ Bump G p a) ∧ (G.degree d = 7 ∧ Bump G p d) := by
  obtain ⟨b, c, rp⟩ := spoke geo dp left right
  have key {z} (e : G.Adj p z) (dz : G.degree z = 5) : z = b ∨ z = c := by
    obtain ⟨i, rfl⟩ := rp.covers e
    fin_cases i
    · change G.degree h = 5 at dz
      omega
    · exact (na dz).elim
    · exact .inl rfl
    · exact .inr rfl
    exact (nd dz).elim
  obtain ⟨x, y, px, py, xy, dx, dy⟩ := badge.tri
  have deg : G.degree b = 5 ∧ G.degree c = 5 := by
    rcases key px dx with rfl | rfl <;> rcases key py dy with rfl | rfl <;>
      first | exact (xy.ne rfl).elim | exact ⟨dx, dy⟩ | exact ⟨dy, dx⟩
  exact ⟨⟨(badge.clean _ (rp.spoke 1)).resolve_left na,
    b, rp.spoke 2, rp.edge geo.triangular 1, deg.1⟩,
    (badge.clean _ (rp.spoke 4)).resolve_left nd,
    c, rp.spoke 3, (rp.edge geo.triangular 3).symm, deg.2⟩

end
end FourColor.Augment.Local.Straight.Surround.Hinge
