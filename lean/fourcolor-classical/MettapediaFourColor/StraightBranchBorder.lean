import MettapediaFourColor.StraightBranchWideEuler

/-!
# Sharing a two-unit reservation when one or both wings see other degrees
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Border
open Wide Port.Height.Flood

/-- Two units for the triangle at the wing. Up to two further units
can cover a clean centre that lost its opposite reservation. -/
def grant (G : SimpleGraph W) [G.LocallyFinite] (p h : W) : ℕ :=
  if G.degree p = 5 ∧ Triangle G p ∧ G.degree h ≠ 5 ∧ G.degree h ≠ 7 then
    6 - Wide.supplement G p h
  else 0

def extra (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∑ h ∈ G.neighborFinset p, grant G p h

def owes (G : SimpleGraph W) [G.LocallyFinite] (p z : W) : Prop :=
  z ∈ centres G ∧ Clean G z ∧ p ∈ band G z ∧ ¬ Clean G p

def otherClean (G : SimpleGraph W) [G.LocallyFinite] (p z : W) : Prop :=
  ∃ x, G.Adj p x ∧ G.Adj z x ∧ G.degree x = 5 ∧ Clean G x

def transfer (G : SimpleGraph W) [G.LocallyFinite] (p z : W) : ℕ :=
  if owes G p z then if otherClean G p z then 2 else 1 else 0

omit [Fintype W] in
theorem unusual (off : ¬Clean G p) : ∃ h, G.Adj p h ∧ G.degree h ≠ 5 ∧ G.degree h ≠ 7 := by
  unfold Clean at off
  push Not at off
  exact off

omit [Fintype W] in
theorem bonus_two (dp : G.degree p = 5) (tri : Triangle G p) (off : ¬Clean G p) :
    2 ≤ extra G p := by
  obtain ⟨h, e, m, n⟩ := unusual off
  refine le_trans (b := grant G p h) ?_
    (Finset.single_le_sum (f := grant G p) (fun _ _ => Nat.zero_le _)
      ((G.mem_neighborFinset _ _).mpr e))
  rw [grant, ite_eq_left ⟨dp, tri, m, n⟩, Wide.supplement, ite_eq_left ⟨dp, m, n⟩]
  split_ifs <;> decide

theorem credit (cz : z ∈ owing G) (clean : Clean G z) (lost : z ∉ secured G) :
    2 ≤ ∑ p ∈ Fives G, transfer G p z := by
  have one : ¬ ∀ p ∈ band G z, Clean G p :=
    fun v => lost (Finset.mem_filter.mpr ⟨cz, (Finset.mem_filter.mp cz).1, clean, v⟩)
  push Not at one
  obtain ⟨p, hp, op⟩ := one
  obtain ⟨zp, dp, x, zx, px, dx⟩ := in_band.mp hp
  have mz := (Finset.mem_filter.mp cz).1
  have pz : owes G p z := ⟨mz, clean, hp, op⟩
  have mp : p ∈ Fives G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, dp⟩
  by_cases cx : Clean G x
  · have eq : transfer G p z = 2 := by
      have oc : otherClean G p z := ⟨x, px, zx, dx, cx⟩
      simp [transfer, pz, oc]
    rw [← eq]
    exact Finset.single_le_sum (f := fun t => transfer G t z) (fun _ _ => Nat.zero_le _) mp
  have xz : owes G x z :=
    ⟨mz, clean, in_band.mpr ⟨zx, dx, p, zp, px.symm, dp⟩, cx⟩
  have mx : x ∈ Fives G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, dx⟩
  have sub : ({p, x} : Finset W) ⊆ Fives G := by simp [Finset.insert_subset_iff, mp, mx]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := fun t => transfer G t z) (fun _ _ _ => Nat.zero_le _))
  simp only [Finset.sum_insert (by simp [px.ne] : p ∉ ({x} : Finset W)), Finset.sum_singleton,
    transfer, pz, xz, ↓reduceIte]
  split_ifs <;> decide

variable (guard : Guards R) (blocked : ¬ SmallMove geo)
include guard blocked

/-- A clean centre forces both of its wings to have just two
pentagonal neighbours. In particular neither wing can be a centre. -/
theorem sole (op : owes G p z) (ox : owes G p x) : z = x := by
  obtain ⟨zp, dp, y, zy, py, dy⟩ := in_band.mp op.2.2.1
  have dz := (mem_centre.mp op.1).1
  have small := wing geo guard blocked op.2.1 op.1 py zp.symm zy.symm dp dy
  have small' := wing geo guard blocked op.2.1 op.1 py.symm zy.symm zp.symm dy dp
  obtain ⟨dx, many⟩ := mem_centre.mp ox.1
  have xp := (in_band.mp ox.2.2.1).1
  rcases third zp.symm py dz dy zy.ne small xp.symm dx with dist | rfl
  · exact dist.symm
  omega

theorem share (op : owes G p z) :
    2 + transfer G p z ≤ extra G p := by
  obtain ⟨zp, dp, y, zy, py, dy⟩ := in_band.mp op.2.2.1
  have dz := (mem_centre.mp op.1).1
  have small := wing geo guard blocked op.2.1 op.1 py zp.symm zy.symm dp dy
  have tri : Triangle G p := ⟨z, y, zp.symm, py, zy, dz, dy⟩
  obtain ⟨h, ph, nh, off⟩ := unusual op.2.2.2
  have no (x) (cx : Clean G x) : ¬ G.Adj h x := fun e => (cx _ e.symm).elim nh off
  have hz := no z op.2.1
  have unique {x} (px : G.Adj p x) (hx : G.Adj h x) (dx : G.degree x = 5) : x = y := by
    rcases third zp.symm py dz dy zy.ne small px dx with rfl | hit
    · exact (hz hx).elim
    exact hit
  have noDouble : ¬ Double G p h := by
    rintro ⟨a, b, pa, ha, pb, hb, ne, da, db⟩
    exact ne ((unique pa ha da).trans (unique pb hb db).symm)
  have noBump : otherClean G p z → ¬ Bump G p h := by
    rintro ⟨x, px, zx, dx, cx⟩ ⟨v, pv, hv, dv⟩
    rcases third zp.symm py dz dy zy.ne small px dx with rfl | rfl
    · exact zx.ne rfl
    exact no _ cx ((unique pv hv dv) ▸ hv)
  refine le_trans (b := grant G p h) ?_
    (Finset.single_le_sum (f := grant G p) (fun _ _ => Nat.zero_le _)
      ((G.mem_neighborFinset _ _).mpr ph))
  rw [grant, ite_eq_left ⟨dp, tri, nh, off⟩, Wide.supplement,
    ite_eq_left ⟨dp, nh, off⟩, ite_eq_right noDouble, transfer, ite_eq_left op]
  split_ifs <;> first | decide | exact (noBump ‹_› ‹_›).elim

theorem debit (dp : G.degree p = 5) (tri : Triangle G p) (off : ¬Clean G p) :
    2 + (∑ z ∈ Fives G, transfer G p z) ≤ extra G p := by
  by_cases ex : ∃ z, owes G p z
  · obtain ⟨z, op⟩ := ex
    rw [Finset.sum_eq_single z]
    · exact share geo guard blocked op
    · intro x _ ne
      have n : ¬ owes G p x := fun u => ne (sole geo guard blocked u op)
      simp [transfer, n]
    intro bad
    exact (bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_centre.mp op.1).1⟩)).elim
  push Not at ex
  simpa [transfer, ex] using bonus_two dp tri off

end Border

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
