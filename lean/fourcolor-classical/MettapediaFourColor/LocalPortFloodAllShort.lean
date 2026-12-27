import MettapediaFourColor.LocalPortFloodChainChoices

/-!
# Every end of a pentagonal petal can be chosen
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


variable {k : ℕ} [NeZero k] {L : Layout 0 k} {A B : Set (Fin k)}

theorem ChainTest.tie (h : ChainTest L A) (play : L.Strategy A) : Tie L A :=
  OptionAt.tie ⟨h.test,h.pins,h.sides,play⟩

theorem cover_axis {s : Fin k} {t : Index 0} (f : Axis L t s) (h : Tie L A)
    (test : ∀ i j, L.width i = 1 → L.Joined i j → j ∈ A ∨ s - j ∈ A) :
    AllShort L := fun i j w e => h.at_either f (test i j w e)

theorem cover_two {s s' : Fin k} {t t' : Index 0}
    (f : Axis L t s) (g : Axis L t' s') (h : Tie L A) (b : Tie L B)
    (test : ∀ i j, L.width i = 1 → L.Joined i j →
      (j ∈ A ∨ s - j ∈ A) ∨ (j ∈ B ∨ s' - j ∈ B)) : AllShort L :=
  fun i j w e => (test i j w e).elim (h.at_either f) (b.at_either g)

theorem all55555 : AllShort Rim55555.shell := by
  have a := rim5_test.tie rim5_strategy
  refine cover_two (t := 0) (s := 1) (t' := 1) (s' := 2) ?_ ?_ a a ?_
  all_goals
    simp only [Axis,Layout.Joined,tips,Set.mem_ofPred_eq]
    decide +kernel

theorem all55556 : AllShort arcSix := by
  have e : Axis arcSix 3 4 := by unfold Axis Layout.Joined; decide +kernel
  refine cover_two e e (rim6_test.tie four_strategy) chain55556 ?_
  simp only [Layout.Joined,tips,tie55556,Set.mem_ofPred_eq]
  decide +kernel

theorem all55566 : AllShort Rim55566.shell := by
  refine cover_axis (t := 2) (s := 3) ?_ chain55566 ?_
  all_goals
    simp only [Axis,Layout.Joined,tie55566,Set.mem_ofPred_eq]
    decide +kernel

theorem all56556 : AllShort Rim56556.shell := by
  have e : Axis Rim56556.shell 0 1 := by unfold Axis Layout.Joined; decide +kernel
  refine cover_two e e (rim7_test.tie rim7_strategy) chain56556 ?_
  simp only [Layout.Joined,third,tie56556,Set.mem_ofPred_eq]
  decide +kernel

theorem all56665 : AllShort arcEight := by
  have e : Axis arcEight 4 0 := by unfold Axis Layout.Joined; decide +kernel
  refine cover_two e e (rim8_test.tie tri_strategy) chain55666 ?_
  simp only [Layout.Joined,third,lastChain,Set.mem_ofPred_eq]
  decide +kernel

theorem all56566 : AllShort Rim56566.shell := by
  refine cover_axis (t := 2) (s := 4) ?_ chain56566 ?_
  all_goals
    simp only [Axis,Layout.Joined,tie56566,Set.mem_ofPred_eq]
    decide +kernel

theorem all56666 : AllShort Rim56666.shell := by
  refine cover_axis (t := 0) (s := 1) ?_ (one_run_test.tie one_run_strategy) ?_
  all_goals
    simp only [Axis,Layout.Joined,oneRun,Set.mem_ofPred_eq]
    decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
