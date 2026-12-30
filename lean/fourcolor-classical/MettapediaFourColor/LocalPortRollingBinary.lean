import MettapediaFourColor.LocalPortRollingGrid

/-!
# Binary paths for the counts of actual openings
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

namespace Current
open Triple (Blocked dart rate)
variable {W : Type} {G : SimpleGraph W} {R : Data G} [G.LocallyFinite]
  {P : (W → Ink) → Prop} {S : W → Prop} {a b c d x y z u v : W}

section
variable [Fintype W] [DecidableEq W]
open Balance

def load (P : (W → Ink) → Prop) (G : SimpleGraph W) (u v : W) : ℕ :=
  (4 * Moment.count P G u v).toNat

local notation "width" => 2 * Nat.card W + 3

/-- Two bits per vertex, a factor four for the integer scale of the
link inequality, and a final bit for a possible equality at the bound. -/
theorem capacity (P : (W → Ink) → Prop) (G : SimpleGraph W) (u v : W) :
    load P G u v < 2 ^ (width) := by
  have cap : 4 * Fintype.card (W → Ink) < (2:ℕ) ^ (width) := by
    rw [Fintype.card_fun,Nat.card_eq_fintype_card,pow_add,pow_mul,
      show Fintype.card Ink = 2^2 by decide +kernel]
    have pos : 0 < (2^2) ^ Fintype.card W := by positivity
    omega
  have h : Moment.count P G u v ≤ ∑ _ : W → Ink, (1:ℤ) := by
    apply Finset.sum_le_sum
    intro p _
    split <;> decide
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  unfold load
  omega

theorem Reach.grid (path : Reach R S y z) (pass : Passed)
    (plane : Plane R) (cuts : Slope.Disks R) (blocked : Blocked R S P)
    (start : Slope.Five G S y) (left : G.Adj y u) (right : G.Adj z v) :
    ∃ d, Grid (width) (load P G y u) (load P G z v) d true true := by
  induction path generalizing v with
  | refl =>
    have same := blocked.pentagon start.1 start.2 left right
    exact ⟨_,Balance.row (x := load P G y u) (by unfold load; rw [same]) (capacity P G y v)⟩
  | @tail a b _ step ih =>
    rcases step with ⟨_,last,e⟩|link
    · have eq : load P G b v = load P G a b := by
        unfold load
        rw [← blocked.pentagon last.1 last.2 e.symm right, symmetric P G b a]
      rw [eq]
      exact ih e
    obtain ⟨_,_,⟨k,ak⟩,_⟩ := link.ends
    obtain ⟨i,j,_,_,pay⟩ := link.toll pass plane cuts blocked.atlas.geo ak right
    obtain ⟨d,g⟩ := ih ak
    have le : load P G a k ≤ load P G b v := by
      have cost := pay P blocked
      have pos : 0 ≤ Moment.count P G i j := Moment.nonneg
      unfold load
      omega
    exact ⟨_,g.join (Balance.row le (capacity P G b v))⟩

end

/-- An arithmetic proof using only digit comparisons to close the loop. -/
theorem Circuit.binary_repair [Finite W] (net : Circuit R S) (pass : Passed)
    (plane : Plane R) (cuts : Slope.Disks R) (atlas : Triple.Atlas R) :
    ∃ i j, G.Adj i j ∧ S i ∧ ∀ p, Defect G i j p →
      ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite W
  obtain ⟨y,z,link,path⟩ := net
  obtain ⟨_,atZ,⟨u,left⟩,v,right⟩ := link.ends
  obtain ⟨i,j,e,h,charge⟩ := link.toll pass plane cuts atlas.geo left right
  refine ⟨i,j,e,h,fun p start => ?_⟩
  by_contra fail
  let P := Vertex.Route (erase G S) p
  have blocked : Blocked R S P := ⟨atlas,.orbit _ p,fun q r ok => fail ⟨q,r,ok⟩⟩
  have pos : 0 < Moment.count P G i j := counted.mpr ⟨p,start,.refl⟩
  have pay := charge P blocked
  have lo : 0 ≤ Moment.count P G y u := Moment.nonneg
  have increased : load P G y u < load P G z v := by unfold load; omega
  obtain ⟨d,back⟩ := path.grid pass plane cuts blocked atZ right left
  have gone := Balance.row increased.le (capacity P G z v)
  have impossible := ((gone.join back).cycle rfl).1
  simp [increased.ne] at impossible

end Current

end
end FourColor.Augment.Local.Port.Dual.Rolling
