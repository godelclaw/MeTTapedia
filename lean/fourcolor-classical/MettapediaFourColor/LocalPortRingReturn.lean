import MettapediaFourColor.LocalPortCrossSide

/-!
# Following crossings until a high rim fails

A free step starts at a high hub, crosses a six flanked by
unpaid fives and ends at the opposite high hub. When every
step stays inside a set of hubs and every six there is free,
each step can be read in reverse. One six forces alternation
around the entire rim of its hub.
-/

namespace FourColor.Augment.Local.Port.Ring
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  {H : V → Prop} {x y z u v : V}

def Step (G : SimpleGraph V) [G.LocallyFinite] (y z : V) :=
  7 ≤ G.degree y ∧ ∃ x, Budget.Clear G y x ∧ Budget.Across G y x z

def Exit (G : SimpleGraph V) [G.LocallyFinite] (y : V) :=
  ∃ x, G.Adj y x ∧ G.degree x = 6 ∧ ¬ Budget.Clear G y x

structure Circuit (G : SimpleGraph V) [G.LocallyFinite] (H : V → Prop) : Prop where
  high : ∀ ⦃y⦄, H y → 7 ≤ G.degree y
  start : ∀ ⦃y⦄, H y → ∃ x, G.Adj y x ∧ G.degree x = 6
  send : ∀ ⦃y x⦄, H y → G.Adj y x → G.degree x = 6 →
    Budget.Clear G y x ∧ ∃ z, H z ∧ Budget.Across G y x z

namespace Circuit
variable (f : Circuit G H) (law : Budget.SingleSide G) (geo : WheelGeometricDomain.Data R)

include f law in
theorem alone (hy : H y) (e : G.Adj y x) (six : G.degree x = 6)
    (xu : G.Adj x u) (yu : G.Adj y u) (uv : G.Adj u v) (yv : G.Adj y v)
    (low : 5 ≤ G.degree v) : G.degree v = 6 := by
  obtain ⟨cl,z,hz,a⟩ := f.send hy e six
  obtain ⟨five,free⟩ := cl.sides _ xu yu
  have far := (f.send hz a.second.symm six).1
  have incoming : Budget.Arrival G y x := ⟨z,f.high hz,far,a.reverse (f.high hy)⟩
  have single := law incoming xu yu five free
  have ne : G.degree v ≠ 5 := fun h => single ⟨v,uv,yv,h⟩
  have top : ¬7 ≤ G.degree v := fun h => Nat.not_lt_of_ge free.le
    (Budget.fee_one G five yu.symm (f.high hy) uv h yv.ne)
  omega

def Side (G : SimpleGraph V) [G.LocallyFinite] (y u : V) :=
  G.degree u = 6 ∨ (G.degree u = 5 ∧ Budget.fee G y u = 0 ∧
    ∀ v, G.Adj y v → G.Adj u v → G.degree v = 6)

include f law geo in
theorem rim (hy : H y) (yu : G.Adj y u) : Side G y u := by
  obtain ⟨x,e,six⟩ := f.start hy
  let d : G.Dart := ⟨(y,x),e⟩
  let n := G.degree y - 5
  have size : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (geo.minimum_degree y)).symm
  let p := petal R d (n := n)
  have anchor : p 0 = x := by
    change (WheelNeighborhood.around R d 0).snd = _
    rw [WheelNeighborhood.around,pow_zero]
    rfl
  have spoke (i) : G.Adj y (p i) := petal_adjacent R d i
  have step (i : Index n) (h : Side G y (p i)) : Side G y (p (i+1)) := by
    have link : G.Adj (p i) (p (i+1)) := (Fan.read geo d size).next i
    rcases h with s|⟨_,_,a⟩
    · obtain ⟨five,free⟩ := (f.send hy (spoke i) s).1.sides _ link (spoke _)
      exact .inr ⟨five,free,fun v yv uv =>
        f.alone law hy (spoke i) s link (spoke _) uv yv (geo.minimum_degree v)⟩
    exact .inl (a _ (spoke _) link)
  have all (j : ℕ) : Side G y (p (j : Index n)) := by
    induction j with
    | zero =>
      rw [Nat.cast_zero,anchor]
      exact .inl six
    | succ j ih =>
      rw [Nat.cast_succ]
      exact step _ ih
  obtain ⟨j,hj⟩ := WheelNeighborhood.covers R d geo.cyclic size yu
  change p j = u at hj
  simpa only [Fin.cast_val_eq_self,hj] using all j.val

end Circuit
end
end FourColor.Augment.Local.Port.Ring
