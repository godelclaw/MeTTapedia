import MettapediaFourColor.LocalPortPartition

/-!
# Each marked interval is a disk

The hub joins all petals in its region. Other regions use their
interval order. For the complement of an interval, the hub can
always get out through an omitted petal. At least one of its first
two boundary slots is free of that interval.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
set_option maxSynthPendingDepth 10
variable {n k : ℕ} [NeZero k] {J V : Type} {G : SimpleGraph V} {x : V}
  {P : Index n → V} {z : Fin k → V} {L : Layout n k}

namespace Partition
variable {a : Partition n k J} (v : Valid a L) (g : Frame G x P z L)
local notation "K" => a.patch x P z

include v g
theorem central : Region.Patch G x (K a.hub) := by
  refine ⟨(center g _).mpr rfl,?_,?_⟩
  · intro u h off
    obtain ⟨i,rfl,e⟩ := outside g h off
    obtain ⟨t,c,d⟩ := v.support _ _ e
    exact ⟨P t,(on_rim g _ _).mpr c,g.spoke t,g.supports t i d⟩
  exact fun _ h s _ l r => (layer v g _).independent _ ⟨h,s⟩ _ ⟨l,r⟩

theorem connected (j : J) : (G.induce (K j)).Connected := by
  by_cases root : j = a.hub
  · subst j
    exact (central v g).connected
  obtain ⟨h,hh,before⟩ := (v.interval j root).1
  let c : K j := ⟨P h,(on_rim g _ _).mpr hh⟩
  have petals (i : Index n) (hi : a.petal i = j) :
      (G.induce (K j)).Reachable c ⟨P i,(on_rim g _ _).mpr hi⟩ := by
    induction i using WellFounded.induction (measure (fun t : Index n => t.val)).wf with
    | h i ih =>
      by_cases eq : i = h
      · subst i
        exact .refl _
      obtain ⟨pos,prev⟩ := before i hi eq
      have sm : (i-1).val < i.val := by
        rw [Fin.val_sub_one_of_ne_zero (show i ≠ 0 from fun e => by simp [e] at pos)]
        omega
      refine (ih (i-1) sm prev).trans (Adj.reachable ?_)
      have e := g.next (i-1)
      rw [sub_add_cancel] at e
      exact e
  have reach (u : K j) : (G.induce (K j)).Reachable c u := by
    obtain ⟨u,h⟩ := u
    rcases h with ⟨_,e⟩|⟨i,rfl,e⟩|⟨l,rfl,e⟩
    · exact (root e.symm).elim
    · exact petals _ e
    obtain ⟨t,f,w⟩ := v.support _ _ e
    exact (petals _ f).trans (Adj.reachable (g.supports t l w))
  let _ : Nonempty (K j) := ⟨c⟩
  exact ⟨fun u w => (reach u).symm.trans (reach w)⟩

variable [Finite V] [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (con : G.Connected) (ord : L.Ordered)
include geo con ord

theorem complement (j : J) : (G.induce (K j)ᶜ).Connected := by
  by_cases root : j = a.hub
  · subst j
    exact (central v g).complement geo con
  obtain ⟨r,e⟩ := (v.interval j root).2
  have out := mt (center (a := a) g j).mp (Ne.symm root)
  have miss := mt (on_rim (a := a) g r j).mp e
  have free : ∃ i, L.Joined r i ∧ a.pin i ≠ some j := by
    by_cases h : a.pin (L.start r) = some j
    · refine ⟨L.start r + 1,⟨⟨1,by have := ord.positive r; omega⟩,?_⟩,v.spaced _ _ h⟩
      change L.slot r 1 = _
      rw [show (1:ℕ) = 0+1 by rfl,L.step,L.first]
    exact ⟨L.start r,⟨⟨0,Nat.zero_lt_succ _⟩,L.first r⟩,h⟩
  obtain ⟨i,join,ne⟩ := free
  exact Region.attached geo con out miss (g.spoke _) (g.supports _ _ join)
    (mt (at_pin g i j).mp ne) (g.outer i) (layer v g j)

theorem regions : Region.Regions G K :=
  ⟨fun _ _ _ => unique g,connected v g,complement v g geo con ord⟩

end Partition
end
end FourColor.Augment.Local.Port.Wheel
