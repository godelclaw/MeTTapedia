import MettapediaFourColor.StraightRelayGap

/-! # Each transfer arrives once and lands between two clear sites -/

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

def Sends (G : SimpleGraph W) [G.LocallyFinite] (a z : W) := ∃ b, Pass G a b z

def Takes (G : SimpleGraph W) [G.LocallyFinite] (b z : W) := ∃ a, Pass G a b z

def sent (G : SimpleGraph W) [G.LocallyFinite] (a z : W) : ℕ :=
  if Sends G a z then 2 else 0

def due (G : SimpleGraph W) [G.LocallyFinite] (b z : W) : ℕ :=
  if Takes G b z then 2 else 0

def load (G : SimpleGraph W) [G.LocallyFinite] (b z : W) :=
  BareRim.pay G z + due G b z

omit [Fintype W] in
theorem Pass.ends_unique (e : Pass G a b z) (f : Pass G c t z) : c = a ∧ t = b := by
  obtain ⟨p,zp,cp,w⟩ := f.fromFive
  obtain ⟨ap,hp⟩ := e.sources zp w.1
  have eq := hp.sole f.src e.src cp ap
  exact ⟨eq,(e.ends f.right f.dst).resolve_left (fun r => f.diff (eq.trans r.symm))⟩

theorem Pass.unmarked (e : Pass G a b z) : BareRim.pay G z = 0 := by
  by_contra no
  obtain ⟨p,hp,zp⟩ := BareRim.marked (Nat.pos_of_ne_zero no)
  exact hp.2 ⟨_,(e.sources zp hp.1).1.symm,e.src⟩

omit [Fintype W] in
theorem Pass.gap (e : Pass G a b z) : due G a z = 0 := by
  apply ite_eq_right
  rintro ⟨_,f⟩
  exact e.diff (e.ends_unique f).2

theorem limit : load G a z ≤ 2 := by
  by_cases t : Takes G a z
  · obtain ⟨b,e⟩ := t
    unfold load due
    rw [e.unmarked]
    split <;> decide
  simp only [load,due,ite_eq_right t,add_zero]
  unfold BareRim.pay
  split_ifs <;> decide

include geo h
theorem Pass.clears (e : Pass G a b z) (zt : G.Adj z t) (bt : G.Adj b t) :
    load G b t = 0 := by
  obtain ⟨_,nxt,p,tp,ap,priv⟩ := e.next zt bt
  have no : ¬Takes G b t := by
    rintro ⟨c,f⟩
    obtain ⟨cp,_⟩ := f.sources tp priv.1
    have := priv.sole e.src f.src ap cp
    exact nxt (this.symm ▸ f.left.symm)
  simp only [load,due,ite_eq_right no,add_zero]
  by_contra positive
  obtain ⟨q,hq,tq⟩ := BareRim.marked (Nat.pos_of_ne_zero positive)
  exact priv.2 (joint_flanks geo h.toLastRules hq priv.1 ⟨a,ap.symm,e.src⟩ tq tp).1

theorem beside (high : 7 ≤ G.degree a) (ap : G.Adj a p) (zp : G.Adj z p)
    (priv : Private G p) : load G a z = 0 := by
  have no : ¬Takes G a z := by
    rintro ⟨c,f⟩
    obtain ⟨cp,_⟩ := f.sources zp priv.1
    exact f.diff (priv.sole f.src high cp ap)
  simp only [load,due,ite_eq_right no,add_zero]
  by_contra positive
  obtain ⟨q,hq,zq⟩ := BareRim.marked (Nat.pos_of_ne_zero positive)
  exact priv.2 (joint_flanks geo h.toLastRules hq priv.1 ⟨a,ap.symm,high⟩ zq zp).1

omit geo h in
theorem total (G : SimpleGraph W) [G.LocallyFinite] :
    (∑ a ∈ LargeFaces G, ∑ z ∈ G.neighborFinset a, sent G a z) =
    ∑ a ∈ LargeFaces G, ∑ z ∈ G.neighborFinset a, due G a z := by
  let bank := fun f : W → W → Prop =>
    ((LargeFaces G) ×ˢ Finset.univ).filter fun t => G.Adj t.1 t.2 ∧ f t.1 t.2
  have cost (f : W → W → Prop) :
      (∑ a ∈ LargeFaces G, ∑ z ∈ G.neighborFinset a, if f a z then 2 else 0) =
      (bank f).card * 2 := by
    have lem (a : W) : G.neighborFinset a = Finset.univ.filter (G.Adj a) := by ext; simp
    rw [← smul_eq_mul,← Finset.sum_const]
    unfold bank
    rw [Finset.sum_filter,Finset.sum_product]
    exact Finset.sum_congr rfl fun a _ => by
      rw [lem,Finset.sum_filter]
      simp only [ite_and]
  unfold due sent
  rw [cost,cost]
  congr 1
  refine Finset.card_bij' (fun t m => (Classical.choose
    (show Sends G t.1 t.2 from (Finset.mem_filter.mp m).2.2),t.2))
    (fun t m => (Classical.choose
    (show Takes G t.1 t.2 from (Finset.mem_filter.mp m).2.2),t.2)) ?_ ?_ ?_ ?_
  · intro t m
    have e := Classical.choose_spec (show Sends G t.1 t.2 from (Finset.mem_filter.mp m).2.2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,e.dst⟩,Finset.mem_univ _⟩,e.right.symm,_,e⟩
  · intro t m
    have e := Classical.choose_spec (show Takes G t.1 t.2 from (Finset.mem_filter.mp m).2.2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,e.src⟩,Finset.mem_univ _⟩,e.left.symm,_,e⟩
  · intro t m
    have e := Classical.choose_spec (show Sends G t.1 t.2 from (Finset.mem_filter.mp m).2.2)
    exact Prod.ext (e.ends_unique (Classical.choose_spec (show Takes G _ _ from ⟨_,e⟩))).1 rfl
  intro t m
  have e := Classical.choose_spec (show Takes G t.1 t.2 from (Finset.mem_filter.mp m).2.2)
  exact Prod.ext (e.ends_unique (Classical.choose_spec (show Sends G _ _ from ⟨_,e⟩))).2 rfl

end Relay
end
end FourColor.Augment.Local.Straight.Surround
