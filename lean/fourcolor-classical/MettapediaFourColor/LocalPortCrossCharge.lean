import MettapediaFourColor.LocalPortCrossMate

/-!
# Charging an ordered side through the opposite high vertex

A request from y along x counts one for each unpaid side u of the
clear spoke that meets another five on the rim. At the destination
z the corresponding side v is a six. Two sides use distinct slots.
For each fixed x reverse uniqueness prevents a second source from
charging the same z. Summation over the high vertices cancels the
transfers exactly. Unused slots incur no cost.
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


def paired (G : SimpleGraph V) [G.LocallyFinite] (y u : V) :=
  ∃ a, G.Adj u a ∧ G.Adj y a ∧ G.degree a = 5

def tails (G : SimpleGraph V) [G.LocallyFinite] (y x : V) : Finset V :=
  Finset.univ.filter fun u => G.Adj x u ∧ G.Adj y u ∧ paired G y u

def slots (G : SimpleGraph V) [G.LocallyFinite] (z x : V) : Finset V :=
  Finset.univ.filter fun v => G.Adj x v ∧ G.Adj z v ∧ G.degree v = 6

def due (G : SimpleGraph V) [G.LocallyFinite] (y x : V) :=
  if Clear G y x then (tails G y x).card else 0

def grant (G : SimpleGraph V) [G.LocallyFinite] (z x : V) :=
  if Arrival G z x then (slots G z x).card else 0

def claim (G : SimpleGraph V) [G.LocallyFinite] (y : V) := ∑ x, due G y x

def allowance (G : SimpleGraph V) [G.LocallyFinite] (z : V) := ∑ x, grant G z x

def TailLaw (G : SimpleGraph V) [G.LocallyFinite] :=
  ∀ ⦃y x z u v⦄, 7 ≤ G.degree y → Clear G y x → Across G y x z →
    u ∈ tails G y x → G.Adj u v → G.Adj x v → G.Adj z v → G.degree v = 6

def Delivery (G : SimpleGraph V) [G.LocallyFinite] :=
  ∀ ⦃y x⦄, 7 ≤ G.degree y → Clear G y x → ∃ z, Across G y x z

variable (geo : WheelGeometricDomain.Data R)
include geo

theorem transfer (law : TailLaw G) (hi : 7 ≤ G.degree y)
    (c : Clear G y x) (a : Across G y x z) : due G y x ≤ grant G z x := by
  have arrives : Arrival G z x := ⟨y,hi,c,a⟩
  rw [due,grant,ite_eq_left c,ite_eq_left arrives]
  have via : ∀ u ∈ tails G y x, ∃ v, v ∈ slots G z x ∧ G.Adj u v := by
    intro u h
    obtain ⟨xu,yu,_⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨v,xv,zv,uv⟩ := a.mate geo c.six xu yu
    exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,xv,zv,law hi c a h uv xv zv⟩,uv⟩
  let _ : Nonempty V := ⟨x⟩
  choose! pick good step using via
  apply Finset.card_le_card_of_injOn pick (fun _ h => good _ h)
  intro u hu t ht eq
  obtain ⟨xu,yu,_⟩ := (Finset.mem_filter.mp hu).2
  obtain ⟨xt,yt,_⟩ := (Finset.mem_filter.mp ht).2
  obtain ⟨xv,zv,_⟩ := (Finset.mem_filter.mp (good u hu)).2
  have five := (c.sides _ xu yu).1
  have five' := (c.sides _ xt yt).1
  have big := a.high
  exact other_side geo xv a.second zv.symm xu (step u hu).symm xt
    (eq.symm ▸ (step t ht).symm) (by rintro rfl; omega) (by rintro rfl; omega)

def receipt (G : SimpleGraph V) [G.LocallyFinite] (z x : V) :=
  ∑ y ∈ high G, if Across G y x z then due G y x else 0

def paid (G : SimpleGraph V) [G.LocallyFinite] (z : V) := ∑ x, receipt G z x

theorem receipt_bound (law : TailLaw G) (z x : V) : receipt G z x ≤ grant G z x := by
  by_cases h : Arrival G z x
  · obtain ⟨y,hi,c,a⟩ := h
    have mem : y ∈ high G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    rw [receipt,Finset.sum_eq_single_of_mem y mem,ite_eq_left a]
    · exact transfer geo law hi c a
    intro w hw ne
    apply ite_eq_right
    intro b
    exact ne ((b.reverse (Finset.mem_filter.mp hw).2).unique geo (a.reverse hi) c.six)
  have f : receipt G z x = 0 := by
    refine Finset.sum_eq_zero fun y hy => ?_
    unfold due
    split_ifs with a c
    · exact False.elim (h ⟨y,(Finset.mem_filter.mp hy).2,c,a⟩)
    all_goals rfl
  exact f.le.trans (Nat.zero_le _)

theorem paid_bound (law : TailLaw G) (z : V) : paid G z ≤ allowance G z :=
  Finset.sum_le_sum fun x _ => receipt_bound geo law z x

theorem spoke_balance (send : Delivery G) (x : V) :
    (∑ z ∈ high G, receipt G z x) = ∑ y ∈ high G, due G y x := by
  unfold receipt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  by_cases c : Clear G y x
  · obtain ⟨z,a⟩ := send (Finset.mem_filter.mp hy).2 c
    have mem : z ∈ high G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.high⟩
    rw [Finset.sum_eq_single_of_mem z mem,ite_eq_left a]
    exact fun _ _ ne => ite_eq_right (fun b => ne (b.unique geo a c.six))
  simp [due,c]

theorem total_claim (send : Delivery G) :
    (∑ y ∈ high G, claim G y) = ∑ z ∈ high G, paid G z := by
  unfold claim paid
  rw [Finset.sum_comm,Finset.sum_comm (s := high G)]
  exact Finset.sum_congr rfl fun x _ => (spoke_balance geo send x).symm

theorem shared_edge (law : TailLaw G) (h : 0 < paid G z) :
    ∃ x v, Arrival G z x ∧ G.Adj x v ∧ G.Adj z v ∧ G.degree v = 6 := by
  have pos := h.trans_le (paid_bound geo law z)
  by_contra! no
  have zero : allowance G z = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    unfold grant
    split
    · rename_i a
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
      intro v hv
      obtain ⟨xv,zv,six⟩ := (Finset.mem_filter.mp hv).2
      exact no x v a xv zv six
    rfl
  omega

end
end FourColor.Augment.Local.Port.Wheel.Budget
