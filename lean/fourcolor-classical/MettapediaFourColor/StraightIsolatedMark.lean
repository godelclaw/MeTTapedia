import MettapediaFourColor.StraightIsolatedHigh
import MettapediaFourColor.StraightIsolatedStates
import MettapediaFourColor.StraightPoleStripRules

/-!
# Positions of a bare pentagon on a low spoke
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

def joint (G : SimpleGraph W) [G.LocallyFinite] (z t : W) :=
  ∃ p, BareFive G p ∧ G.Adj z p ∧ G.Adj t p

structure Named (G : SimpleGraph W) [G.LocallyFinite] (z before after : W)
    (x u : View) : Prop where
  mem : u ∈ View.states
  read : u.plain = x
  front : u.r = 4 ↔ joint G z before
  last : u.l = 4 ↔ joint G z after
  away : u.stop ↔ LastSite G z after
  back : u.start ↔ LastSite G z before

variable {z p : W} (h : LastRules R)

omit [Fintype W] in
theorem agree (alone : ApartBare G) (hp : BareFive G p) (e : G.Adj z p) (t : W) :
    (joint G z t ↔ G.Adj t p) ∧ (LastSite G z t ↔ ¬G.Adj t p) := by
  have one {q} (hq : BareFive G q) (f : G.Adj z q) : p = q := by
    by_contra n
    exact alone ⟨hp,hq,n,z,e.symm,f.symm⟩
  refine ⟨⟨?_,fun a => ⟨p,hp,e,a⟩⟩,⟨?_,fun a => ⟨p,hp,e,a⟩⟩⟩
  · rintro ⟨q,hq,f,k⟩
    rwa [one hq f]
  rintro ⟨q,hq,f,k⟩
  rwa [one hq f]

include geo

omit [Fintype W] in
theorem at_zero [Finite W] (d : G.Dart) (num : G.degree d.fst = n + 5) :
    places (n := n) R d 0 = d.snd ∧
    places (n := n) R d 1 = (R.vertexRotation.symm d).snd ∧
    places (n := n) R d (-1) = (R.vertexRotation d).snd := by
  have f := retreat geo d num 0
  have b := advance geo d num 0
  rw [spoke_zero,zero_add] at f
  rw [spoke_zero,zero_sub] at b
  refine ⟨?_,congrArg (fun x : G.Dart => x.snd) f.symm,congrArg (fun x : G.Dart => x.snd) b.symm⟩
  exact congrArg (fun x : G.Dart => x.snd) (spoke_zero (n := n) R d)

omit [Fintype W] in
theorem around_adj [Finite W] (d : G.Dart) (num : G.degree d.fst = n + 5) (i j : Index n) :
    G.Adj (places R d i) (places R d j) ↔ j = i + 1 ∨ i = j + 1 := by
  rw [places,places,petal_edge_iff R d geo.cyclic num geo.triangular geo.triangle_facial]
  constructor <;> rintro (eq|eq)
  · right
    rw [← neg_inj, neg_add,eq]; abel
  · left
    rw [← neg_inj,neg_add,eq]; abel
  · right
    rw [eq]; abel
  left
  rw [eq]; abel

variable (d : G.Dart) (num : G.degree d.fst = 1 + 5)
local notation "z₆" => (places R d : Index 1 → W)
local notation "f₆" => (rowTier R d : Index 1 → ℕ)
include h num

theorem flank (i j : Index 1) (b : BareFive G (z₆ i)) (e : j = i + 1 ∨ i = j + 1) :
    f₆ j = 6 :=
  (tier_of (geo.minimum_degree _)).2.1.mpr
    (bare_hex geo h.cov b.1 b.2 ((around_adj geo d num i j).mpr e))

theorem diagonal (i j k : Index 1) (b : BareFive G (z₆ i))
    (e : j = i + 1 ∨ i = j + 1) (f : k = j + 1 ∨ j = k + 1) (n : i ≠ k) : f₆ k ≠ 5 := by
  intro eq
  have spoke (t : Index 1) : G.Adj d.fst (z₆ t) := petal_adjacent R d _
  have ne : z₆ i ≠ z₆ k := fun he =>
    n (neg_injective (petal_injective R d geo.cyclic num he))
  exact h.stop b ((tier_of (geo.minimum_degree _)).1.mp eq) ne
    (spoke i).symm ((around_adj geo d num i j).mpr e) (spoke j) (spoke k)
      ((around_adj geo d num j k).mpr f)

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
