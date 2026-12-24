import MettapediaFourColor.LocalPortCrossHeat

/-!
# An unpaid flank of an arrival stands alone

At a receiving six, its two sides can meet the demands of unpaid
fives or pay transfers along incident six-six edges. A paired unpaid
five would need both places. The opposite flank at the other hub
already has degree five, ruling this out.
-/
namespace FourColor.Augment.Local.Port.Wheel.Budget
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open CurvatureSixStarSupply EvenWheelBoundaryReading
set_option synthInstance.maxSize 4096
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
    {x y z u v : V}


variable {n : ℕ} (geo : WheelGeometricDomain.Data R)
  (d : G.Dart) (deg : G.degree d.fst = n + 5)
local notation "P" => petal R d (n := n)
local notation "p" => Tile.degrees (n := n) R d
local notation "w" => fun i : Index n => fee G d.fst (P i)
open Tile

def SingleSide (G : SimpleGraph V) [G.LocallyFinite] :=
  ∀ ⦃z x u⦄, Arrival G z x → G.Adj x u → G.Adj z u → G.degree u = 5 → fee G z u = 0 →
    ¬ paired G z u

include geo deg in
theorem arrival_slot {t : Index n → ℕ} (b : Tiling p t (w)) (law : SingleSide G)
    {i j : Index n} (a : Arrival G d.fst (P i)) (e : G.Adj (P i) (P j)) :
    2 * unpaid p (w) j + sixPlace p j ≤ 1 + double p (w) j := by
  by_cases h : p j = 5 ∧ (w) j = 0
  · have no := law a e (petal_adjacent R d j) h.1 h.2
    have r := Fan.read geo d deg
    have l := (r.next (j-1)).symm
    rw [sub_add_cancel] at l
    have left : p (j-1) ≠ 5 := fun f => no ⟨_,l,petal_adjacent R d _,f⟩
    have right : p (j+1) ≠ 5 := fun f => no ⟨_,r.next j,petal_adjacent R d _,f⟩
    have ll := b.low (j-1)
    have rr := b.low (j+1)
    have top := mt (b.high j h.1) (Nat.not_lt_of_ge h.2.le)
    have lo : p (j-1) = 6 ∧ p (j+1) = 6 := by omega
    have u : unpaid p (w) j = 1 := ite_eq_left h
    simp [double,u,sixPlace,h.1,lo.1,lo.2]
  rw [unpaid,ite_eq_right h]
  unfold sixPlace
  split <;> omega

include geo deg in
theorem side_capacity {t : Index n → ℕ} (b : Tiling p t (w)) (law : SingleSide G)
    (hi : 7 ≤ G.degree d.fst) (i : Index n) :
    2 * (sixPlace p i * (unpaid p (w) (i-1) + unpaid p (w) (i+1))) + 2 * hot p i +
        grant G d.fst (P i) ≤
      2 * c p i + due G d.fst (P i) + double p (w) (i-1) + double p (w) (i+1) := by
  by_cases a : Arrival G d.fst (P i)
  · have r := Fan.read geo d deg
    have l := (r.next (i-1)).symm
    rw [sub_add_cancel] at l
    have left := arrival_slot geo d deg b law a l
    have right := arrival_slot geo d deg b law a (r.next i)
    have six : p i = 6 := by
      obtain ⟨_,_,u,_⟩ := a
      exact u.six
    rw [grant_count geo d deg i,marked,ite_eq_left a]
    simp only [show sixPlace p i = 1 from ite_eq_left six,one_mul,
      show hot p i = 0 from ite_eq_right (by omega),
      show c p i = 1 from ite_eq_right (by omega)]
    omega
  rw [grant,ite_eq_right a]
  have first := @Tile.capacity n p (w) i
  have second := due_side geo d deg hi i
  omega

end
end FourColor.Augment.Local.Port.Wheel.Budget
