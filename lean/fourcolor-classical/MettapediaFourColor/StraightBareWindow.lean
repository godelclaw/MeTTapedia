import MettapediaFourColor.StraightBarePair
import MettapediaFourColor.StraightPoleTops
import MettapediaFourColor.StraightPoleAllowance

/-!
# Empty hexagons on a large rim

A marked hexagon pays two units when its large neighbour is unique,
and one to each large neighbour otherwise. A two-unit site has two
hexagonal neighbours in the rim, at least one of which is unmarked.
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Dual.Moment Port.Wheel.Parallel ExceptionalCoreCollision
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y z a b c e t p q r s : W} [Fintype W]
  (geo : WheelGeometricDomain.Data R) (h : StripRules R)

namespace BareRim

def pay (G : SimpleGraph W) [G.LocallyFinite] (z : W) : ℕ :=
  if (nearBare G z).Nonempty then (if JointAt G z then 1 else 2) else 0

def six (G : SimpleGraph W) [G.LocallyFinite] (z : W) : ℕ :=
  if G.degree z = 6 then 1 else 0

def room (G : SimpleGraph W) [G.LocallyFinite] (z : W) : ℕ :=
  if G.degree z = 6 ∧ pay G z = 0 then 2 else 0

theorem marked (hz : 0 < pay G z) : ∃ p, BareFive G p ∧ G.Adj z p := by
  obtain ⟨p, m⟩ : (nearBare G z).Nonempty := by
    by_contra v
    simp [pay, v] at hz
  exact ⟨p, near_iff.mp m⟩

include geo h

theorem flank (high : 7 ≤ G.degree a) (az : G.Adj a z) (at' : G.Adj a t)
    (zt : G.Adj z t) (full : pay G z = 2) : G.degree t = 6 := by
  obtain ⟨p, hp, zp⟩ := marked (show 0 < pay G z by omega)
  have free : ¬JointAt G z := by intro f; simp [pay, f] at full; split at full <;> omega
  have sm := low_at free high az.symm zt at'.ne
  have := geo.minimum_degree t
  by_contra ne
  exact free (joint_flanks geo h.toLastRules hp (by omega) ⟨_, at'.symm, high⟩ zp zt).2

theorem full_clear (high : 7 ≤ G.degree a) (left : Corner R a x z)
    (right : Corner R a z y) (apart : x ≠ y) (far : ¬G.Adj x y)
    (full : pay G z = 2) : 2 ≤ room G x + room G y := by
  have free : ¬JointAt G z := by intro f; simp [pay, f] at full; split at full <;> omega
  obtain ⟨p, hp, zp⟩ := marked (show 0 < pay G z by omega)
  have ax : G.Adj a x := left.1
  have ay : G.Adj a y := right.2.1
  have zx : G.Adj z x := (Corner.rotate _ geo.triangular left).1.symm
  have zy : G.Adj z y := (Corner.rotate _ geo.triangular right).1
  have dx := flank geo h high right.1 ax zx full
  have dy := flank geo h high right.1 ay zy full
  by_cases lx : pay G x = 0
  · simp [room, lx, dx]
  by_cases ry : pay G y = 0
  · simp [room, ry, dy]
  obtain ⟨q, hq, xq⟩ := marked (Nat.pos_of_ne_zero lx)
  obtain ⟨r, hr, yr⟩ := marked (Nat.pos_of_ne_zero ry)
  have eq : q = p := by
    by_contra ne
    exact free (marked_pair geo h high left hq hp ne xq zp).2
  have er : p = r := by
    by_contra ne
    exact free (marked_pair geo h high right hp hr ne zp yr).1
  subst q r
  have ne : a ≠ p := by intro same; have := hp.1; rw [same] at high; omega
  exact ((geo.four_cycle_chord _ _ _ _ ax xq yr.symm ay.symm ne apart).elim
    (fun ap => hp.2 ⟨_, ap.symm, high⟩) far).elim

theorem local_pay (high : 7 ≤ G.degree a) (left : Corner R a x z)
    (right : Corner R a z y) (apart : x ≠ y) (far : ¬G.Adj x y) :
    3 * pay G z + 2 * room G z ≤ 4 * six G z + room G x + room G y := by
  by_cases hz : pay G z = 0
  · unfold room six
    split_ifs <;> omega
  obtain ⟨p, hp, zp⟩ := marked (Nat.pos_of_ne_zero hz)
  have dz := bare_hex geo h.cov hp.1 hp.2 zp.symm
  have one : pay G z ≤ 2 := by unfold pay; split_ifs <;> omega
  have clear : room G z = 0 := by simp [room, hz]
  have site : six G z = 1 := by simp [six, dz]
  by_cases full : pay G z = 2
  · have := full_clear geo h high left right apart far full
    omega
  omega

theorem rim_pay (high : 7 ≤ G.degree a) :
    3 * (∑ z ∈ G.neighborFinset a, pay G z) ≤ 4 * (∑ z ∈ G.neighborFinset a, six G z) := by
  obtain ⟨x, e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a, x), e⟩
  let n := G.degree a - 5
  have num : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (show 5 ≤ G.degree a by omega)).symm
  let z : Index n → W := petal R d
  have pair (i) : Corner R a (z i) (z (i+1)) := hub_corner R d geo.cyclic num i
  have read (i : Index n) : 3 * pay G (z i) + 2 * room G (z i) ≤
      4 * six G (z i) + room G (z (i-1)) + room G (z (i+1)) := by
    have l := pair (i-1)
    rw [sub_add_cancel] at l
    apply local_pay geo h high l (pair i)
    · exact fun eq => steps i (petal_injective R d geo.cyclic num eq)
    intro link
    have edge := petal_edge_iff R d geo.cyclic (n := n) num geo.triangular geo.triangle_facial
    rcases (edge _ _).mp link with v|v
    · rw [sub_add_cancel] at v
      exact (edge i i |>.mpr (.inl v.symm)).ne rfl
    apply not_three (i-1)
    rwa [sub_add_cancel]
  have le := Finset.sum_le_sum (s := Finset.univ) fun i _ => read i
  have back : (∑ i, room G (z (i-1))) = ∑ i, room G (z i) :=
    Equiv.sum_comp (Equiv.subRight (1 : Index n)) (fun i => room G (z i))
  have forth : (∑ i, room G (z (i+1))) = ∑ i, room G (z i) :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) (fun i => room G (z i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, back, forth] at le
  change 3 * (∑ z ∈ G.neighborFinset d.fst, pay G z) ≤ 4 * (∑ z ∈ G.neighborFinset d.fst, six G z)
  rw [sum_petals d num geo.cyclic, sum_petals d num geo.cyclic]
  change 3 * (∑ i, pay G (z i)) ≤ 4 * (∑ i, six G (z i))
  omega

end BareRim
end
end FourColor.Augment.Local.Straight.Surround
