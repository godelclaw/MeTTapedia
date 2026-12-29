import MettapediaFourColor.LocalPortFringeEnds

/-! # A nonnegative boundary turn from at most nine remote fives -/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

open FourColor.Augment.Local.Port.Height.Flood (Fives)

variable [Fintype W] [G.LocallyFinite] [DecidableEq W] (geo : WheelGeometricDomain.Data R)

include geo

theorem step (c : G.Preconnected) (balance : Euler G)
    (k : Together G s) (n : s.Nonempty) (o : s ≠ Finset.univ) (sub : t ⊆ s)
    (few : (remote G t).card < 10) :
    ∃ x ∈ edge G s, 0 ≤ weight G sᶜ x := by
  by_contra fail
  have neg (x) (m : x ∈ edge G s) : weight G sᶜ x < 0 :=
    lt_of_not_ge (fun a => fail ⟨x,m,a⟩)
  have size := four geo c n o (fun x mx => by
    have low := neg x mx
    have sub : starts R sᶜ x ⊆ spokesIn G sᶜ x :=
      fun _ m => mem_spokesIn.mpr ⟨(mem_starts.mp m).1,(mem_starts.mp m).2.choose_spec.1.1⟩
    have bound := Finset.card_le_card sub
    rw [measure geo] at low
    omega)
  have le (x) (mx : x ∈ sᶜ) : weight G sᶜ x + (if x ∈ edge G s then 1 else 0) ≤
      (if x ∈ remote G t then 1 else 0) := by
    by_cases m : x ∈ edge G s
    · have h := neg x m
      rw [ite_eq_left m]
      split <;> omega
    rw [ite_eq_right m,add_zero]
    by_cases h : 0 < weight G sᶜ x
    · have nx := Finset.mem_compl.mp mx
      have empty : ¬(spokesIn G s x).Nonempty := fun a => m (mem.mpr ⟨nx,a⟩)
      have ⟨f,w⟩ := positive_inside geo empty h
      have far : x ∈ remote G t := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j => nx (sub j),f,?_⟩
        rintro ⟨y,hy⟩
        obtain ⟨z,e⟩ := mem_spokesIn.mp hy
        exact empty ⟨y,mem_spokesIn.mpr ⟨sub z,e⟩⟩
      rwa [ite_eq_left far]
    split <;> omega
  have eq : sᶜ ∩ edge G s = edge G s := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  have count : (sᶜ ∩ remote G t).card ≤ (remote G t).card :=
    Finset.card_le_card Finset.inter_subset_right
  have lim : total G sᶜ + ((edge G s).card : ℤ) ≤ ((sᶜ ∩ remote G t).card : ℤ) := by
    simpa [total,Finset.sum_add_distrib,eq] using Finset.sum_le_sum le
  have z := outside geo c balance k n o
  omega

theorem classify (m : x ∈ edge G s) (v : 0 ≤ weight G sᶜ x) :
    (spokesIn G sᶜ x).card ≤ 3 ∨
    (spokesIn G sᶜ x).card = 4 ∧ (starts R sᶜ x).card ≤ 1 := by
  by_cases a : (spokesIn G sᶜ x).card ≤ 3
  · exact .inl a
  have z := positive_runs geo (Finset.card_pos.mp (by omega : 0 < (spokesIn G sᶜ x).card))
    (show (spokesIn G (sᶜ)ᶜ x).Nonempty by simpa using (mem.mp m).2)
  rw [measure geo] at v
  right
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
