import MettapediaFourColor.LocalPortFringeObstruction

/-!
# One proper exterior field for arbitrarily many erased regions
-/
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

omit [G.LocallyFinite] in
theorem restore_three (m : x ∉ s) (small : (spokesIn G sᶜ x).card ≤ 3)
    (ok : Vertex.Proper (erase G (· ∈ Insert.insert x s)) p) :
    ∃ r, Vertex.Route (erase G (· ∈ Insert.insert x s)) p r ∧
      Vertex.Proper (erase G (· ∈ s)) r := by
  have spare : ¬(Finset.univ : Finset Ink) ⊆ (spokesIn G sᶜ x).image p := by
    intro sub
    have := (Finset.card_le_card sub).trans Finset.card_image_le
    have k : (Finset.univ : Finset Ink).card = 4 := by decide
    omega
  obtain ⟨a,_,f⟩ := Finset.not_subset.mp spare
  have d := fill_free (x := x) ok a (fun j n e k =>
    f (Finset.mem_image.mpr ⟨j,mem_spokesIn.mpr
      ⟨Finset.mem_compl.mpr (fun z => n (Finset.mem_insert.mpr (.inr z))),e⟩,k⟩))
  rw [Finset.erase_insert m] at d
  exact ⟨_,isolated (Finset.mem_insert_self _ _) p a,d⟩

/-- Each constructor erases one more vertex. The same schedule can be read
backwards, transporting any legal exterior field through every restoration. -/
inductive Schedule (G : SimpleGraph W) [Fintype W] [DecidableEq W] : Finset W → Prop
  | full : Schedule G Finset.univ
  | small {s : Finset W} {x : W} : x ∉ s → (spokesIn G sᶜ x).card ≤ 3 →
      Schedule G (Insert.insert x s) → Schedule G s
  | turn {s : Finset W} {x : W} : x ∈ edge G s → 0 ≤ weight G sᶜ x →
      Schedule G (Insert.insert x s) → Schedule G s

include geo
theorem schedule (c : G.Preconnected) (balance : Euler G)
    (few : (tax G t).card < 12) : Schedule G t := by
  suffices claim : ∀ j : ℕ, ∀ s : Finset W, t ⊆ s →
      Fintype.card W ≤ s.card + j → Schedule G s from
    claim (Fintype.card W) t (Finset.Subset.refl _) (by omega)
  intro j
  induction j with
  | zero =>
    intro s _ b
    rw [Finset.eq_univ_of_card s (le_antisymm (Finset.card_le_univ _) (by omega))]
    exact .full
  | succ j ih =>
    intro s sub b
    by_cases h : s = Finset.univ
    · rw [h]; exact .full
    obtain ⟨x,out,step⟩ := opening geo c balance h
      (lt_of_le_of_lt (Finset.card_le_card (tax_mono sub)) few)
    have next := ih _ (sub.trans (Finset.subset_insert x s))
      (by rw [Finset.card_insert_of_notMem out]; omega)
    exact step.elim (fun a => .small out a next) (fun a => .turn a.1 a.2 next)

theorem Schedule.realize (d : Windows R) (plan : Schedule G t) :
    ∃ p, Vertex.Proper (erase G (· ∈ t)) p := by
  induction plan with
  | full => exact Peel.full.field
  | small n m _ ih =>
    obtain ⟨p,h⟩ := ih
    obtain ⟨q,_,k⟩ := restore_three n m h
    exact ⟨q,k⟩
  | turn n m _ ih =>
    obtain ⟨p,h⟩ := ih
    obtain ⟨q,_,k⟩ := restore geo d n m h
    exact ⟨q,k⟩

omit [DecidableEq W] in
theorem holes (d : Windows R) (c : G.Preconnected) (balance : Euler G)
    (few : (tax G t).card < 12) : ∃ p, Vertex.Proper (erase G (· ∈ t)) p := by
  classical
  exact (schedule geo c balance few).realize geo d

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
