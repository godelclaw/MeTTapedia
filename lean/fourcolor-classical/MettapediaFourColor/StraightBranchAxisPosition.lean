import MettapediaFourColor.StraightBranchAxisFlux

/-!
# The location of a possible excess at a seven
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

namespace Axis
open Port.Height.Flood

/-- On the path w,g,x,p,y around a seven, the middle pentagon p
has a third pentagonal neighbour across the side p,x.
-/
def Spike (G : SimpleGraph W) [G.LocallyFinite] (h : W) : Prop :=
  ∃ w g x p y, G.Adj h w ∧ G.Adj h g ∧ G.Adj h x ∧ G.Adj h p ∧ G.Adj h y ∧
    G.Adj w g ∧ G.Adj g x ∧ G.Adj x p ∧ G.Adj p y ∧
    G.degree w = 5 ∧ G.degree g ≠ 5 ∧ G.degree x = 5 ∧
    G.degree p = 5 ∧ G.degree y = 5 ∧ w ≠ x ∧ g ≠ p ∧ x ≠ y ∧
    Bump G p x ∧ 3 ≤ (atFives G p).card

def debit (G : SimpleGraph W) [G.LocallyFinite] (h : W) : ℤ :=
  if Spike G h then 1 else 0

def bad (G : SimpleGraph W) [G.LocallyFinite] : Finset W :=
  Finset.univ.filter (fun h => G.degree h = 7 ∧ Spike G h)

def feeAt (G : SimpleGraph W) [G.LocallyFinite] (p : W) : ℤ :=
  if Triangle G p then 2 else 1

omit [Fintype W] in
theorem debit_pos : 0 ≤ debit G h := by unfold debit; split <;> decide

omit [Fintype W] in
theorem feeAt_spec : (Triangle G p → feeAt G p = 2) ∧ (¬ Triangle G p → feeAt G p = 1) :=
  ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

omit [Fintype W] in
theorem isolated_fee {t : Prop} [Decidable t] :
    (price (decide t) false false : ℤ) = if t then 2 else 1 := by
  by_cases a : t <;> simp [price, a]

omit [Fintype W] in
include geo in
theorem fee_at [Finite W] (dp : G.degree p = 5)
    (ph : G.Adj p h) (px : G.Adj p x) (hx : G.Adj h x)
    (py : G.Adj p y) (hy : G.Adj h y) (ne : x ≠ y) (dh : G.degree h ≠ 5)
    (nx : G.degree x ≠ 5) (ny : G.degree y ≠ 5) :
    net G h p = feeAt G p := by
  rw [plain geo dp ph px hx py hy ne dh, decide_eq_false nx, decide_eq_false ny, isolated_fee]
  rfl

include geo
omit [Fintype W] in
theorem at_middle [Finite W]
    (w5 : G.degree w = 5) (ng : G.degree g ≠ 5) (x5 : G.degree x = 5)
    (p5 : G.degree p = 5) (y5 : G.degree y = 5)
    (hw : G.Adj h w) (hg : G.Adj h g) (hx : G.Adj h x)
    (hp : G.Adj h p) (hy : G.Adj h y) (wg : G.Adj w g) (gx : G.Adj g x)
    (xp : G.Adj x p) (py : G.Adj p y) (wx : w ≠ x) (gp : g ≠ p)
    (xy : x ≠ y) (hit : Bump G x p) : debit G h = 1 := by
  let _ := Fintype.ofFinite W
  rw [debit, ite_eq_left]
  refine ⟨w,g,x,p,y,hw,hg,hx,hp,hy,wg,gx,xp,py,w5,ng,x5,p5,y5,wx,gp,xy,swap_bump hit,?_⟩
  obtain ⟨z,xz,pz,dz⟩ := hit
  have xz' := xz.ne
  have yz : y ≠ z := by
    rintro rfl
    rcases two_facets geo hx hg gx.symm hp xp gp hy xz with rfl | rfl
    · contradiction
    exact py.ne rfl
  have sub : ({x,y,z} : Finset W) ⊆ atFives G p := by
    simp [Finset.insert_subset_iff, mem_atFives, xp.symm, py, pz, x5, y5, dz]
  exact le_trans (by simp [xy, xz', yz] : 3 ≤ ({x,y,z} : Finset W).card) (Finset.card_le_card sub)

/-- At most one end of a triple can share a further pentagon with its middle. -/
theorem one_end (guard : Guards R) (g : W) (hg : G.Adj h g)
    (gx : G.Adj g x) (ng : G.degree g ≠ 5) (gp : g ≠ p)
    (dx : G.degree x = 5) (dp : G.degree p = 5) (dy : G.degree y = 5)
    (hx : G.Adj h x) (hp : G.Adj h p) (hy : G.Adj h y)
    (xp : G.Adj x p) (py : G.Adj p y) (xy : x ≠ y)
    (l : Bump G x p) (r : Bump G p y) : False := by
  have cap := band_small geo guard dp
  have sub : ({x,y} : Finset W) ⊆ band G p :=
    Finset.insert_subset (in_band.mpr ⟨xp.symm,dx,swap_bump l⟩)
      (Finset.singleton_subset_iff.mpr (in_band.mpr ⟨py,dy,r⟩))
  have eq := Finset.eq_of_subset_of_card_le sub (by simpa [xy] using cap)
  obtain ⟨z,xz,pz,dz⟩ := l
  have zmem : z ∈ band G p := in_band.mpr ⟨pz,dz,x,xp.symm,xz.symm,dx⟩
  rw [← eq, Finset.mem_insert, Finset.mem_singleton] at zmem
  rcases zmem with rfl | rfl
  · exact xz.ne rfl
  rcases two_facets geo hx hg gx.symm hp xp gp hy xz with rfl | rfl
  · contradiction
  exact py.ne rfl

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
