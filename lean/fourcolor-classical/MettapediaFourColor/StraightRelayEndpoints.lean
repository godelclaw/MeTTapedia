import MettapediaFourColor.StraightRelaySlots

/-! # Beginning and end marks of runs of fives -/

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

namespace Relay

def contacts (G : SimpleGraph W) [G.LocallyFinite] (a p : W) :=
  if G.degree p = 5 then ((rim_fives G p).filter (G.Adj a)).card else 0

def closePairs (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  ∑ p ∈ G.neighborFinset a, contacts G a p

def mark (G : SimpleGraph W) [G.LocallyFinite] (p x : W) : ℕ :=
  if G.degree p = 5 ∧ G.degree x ≠ 5 then 1 else 0

omit [Fintype W] in
theorem mark_size (e : mark G p x = 1) : G.degree p = 5 := by
  by_contra v
  simp [mark,v] at e

omit [Fintype W] in
theorem opposite :
    mark G x y + mark G y z ≤ 1 ∧ mark G y x + mark G z y ≤ 1 := by
  by_cases f : G.degree y = 5 <;> unfold mark <;> split_ifs <;> first | decide | omega

omit [Fintype W] in
theorem allowance (px : G.Adj p x) (py : G.Adj p y)
    (ax : G.Adj a x) (ay : G.Adj a y) (ne : x ≠ y) :
    2 * pent G p ≤ mark G p x + mark G p y + contacts G a p := by
  by_cases f : G.degree p = 5
  · have l (d : G.degree x = 5) : x ∈ (rim_fives G p).filter (G.Adj a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨G.mem_neighborFinset _ _ |>.mpr px,d⟩,ax⟩
    have r (d : G.degree y = 5) : y ∈ (rim_fives G p).filter (G.Adj a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨G.mem_neighborFinset _ _ |>.mpr py,d⟩,ay⟩
    simp only [pent,contacts,mark,f,true_and,ite_true]
    by_cases lx : G.degree x = 5
    · by_cases ry : G.degree y = 5
      · have := Finset.one_lt_card.mpr ⟨x,l lx,y,r ry,ne⟩
        split_ifs <;> omega
      have := Finset.card_pos.mpr (show ((rim_fives G p).filter (G.Adj a)).Nonempty from ⟨x,l lx⟩)
      simp [lx,ry]
      omega
    by_cases ry : G.degree y = 5
    · have := Finset.card_pos.mpr (show ((rim_fives G p).filter (G.Adj a)).Nonempty from ⟨y,r ry⟩)
      simp [lx,ry]
      omega
    simp [lx,ry]
  simp [pent,f]

include geo
omit [Fintype W] in
theorem ends [Finite W] {n : ℕ} (d : G.Dart) (num : G.degree d.fst = n + 5) :
    ∃ l r : Index n → ℕ,
    (2 * (rim_fives G d.fst).card ≤ (∑ i, l i) + (∑ i, r i) + closePairs G d.fst) ∧
    (∀ i, l i + l (i+1) ≤ 1) ∧ (∀ i, r i + r (i+1) ≤ 1) ∧
    (∀ i, l i = 1 ∨ r i = 1 → G.degree (petal R d i) = 5) := by
  let z : Index n → W := petal R d
  let l i := mark G (z i) (z (i-1))
  let r i := mark G (z i) (z (i+1))
  refine ⟨l,r,?_,?_,?_,fun i h => h.elim mark_size mark_size⟩
  · have e (i : Index n) : 2 * pent G (z i) ≤ l i + r i + contacts G d.fst (z i) := by
      have u : Corner R d.fst (z (i-1)) (z i) := by
        simpa using hub_corner R d geo.cyclic num (i-1)
      have v : Corner R d.fst (z i) (z (i+1)) := hub_corner R d geo.cyclic num i
      exact allowance (u.rotate R geo.triangular).1.symm (v.rotate R geo.triangular).1
        u.1 v.2.1 (fun eq => steps i (petal_injective R d geo.cyclic num eq))
    have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => e i
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib] at sum
    have count : (rim_fives G d.fst).card = ∑ p ∈ G.neighborFinset d.fst, pent G p := by
      unfold rim_fives pent
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    rw [count,closePairs,sum_petals d num geo.cyclic,sum_petals d num geo.cyclic]
    exact sum
  · intro i
    dsimp only [l]
    rw [add_sub_cancel_right]
    exact opposite.2
  exact fun _ => opposite.1

end Relay
end
end FourColor.Augment.Local.Straight.Surround
