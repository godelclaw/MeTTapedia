import MettapediaFourColor.LocalPortFlankField

/-!
# Short exchange witnesses for all three pairs
-/
namespace FourColor.Augment.Local.Port.Dual.Flank
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber.Layer.Batch
noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open FiniteAntiprism
open Crown (ink)

theorem link01 : pair 0 1 := by
  have done : Vertex.Proper full (paint 012123303021) := check_full _ (by decide +kernel)
  refine ⟨_,done,?_,?_⟩
  · have h0 : Vertex.Proper (gap (pos 0)) (paint 001213303021) :=
      check_gap _ _ (by decide +kernel)
    have r0 := move (ink 1) (by decide +kernel) (initial 0) h0 (by decide +kernel)
    have h1 : Vertex.Proper (gap (pos 0)) (paint 002123303021) :=
      check_gap _ _ (by decide +kernel)
    have r1 := move (ink 3) (by decide +kernel) h0 h1 (by decide +kernel)
    refine r0.trans (r1.trans (?_))
    exact move (ink 1) (by decide +kernel) h1 (fun _ _ h => done (spoke_le h))
      (by decide +kernel)
  · exact move (ink 2) (by decide +kernel) (initial 1) (fun _ _ h => done (spoke_le h))
      (by decide +kernel)

theorem link02 : pair 0 2 := by
  have done : Vertex.Proper full (paint 012313012023) := check_full _ (by decide +kernel)
  refine ⟨_,done,?_,?_⟩
  · have h0 : Vertex.Proper (gap (pos 0)) (paint 003212203031) :=
      check_gap _ _ (by decide +kernel)
    have r0 := move (ink 2) (by decide +kernel) (initial 0) h0 (by decide +kernel)
    have h1 : Vertex.Proper (gap (pos 0)) (paint 003212103032) :=
      check_gap _ _ (by decide +kernel)
    have r1 := move (ink 3) (by decide +kernel) h0 h1 (by decide +kernel)
    refine r0.trans (r1.trans (?_))
    exact move (ink 1) (by decide +kernel) h1 (fun _ _ h => done (spoke_le h))
      (by decide +kernel)
  · have h0 : Vertex.Proper (gap (pos 2)) (paint 012013012023) :=
      check_gap _ _ (by decide +kernel)
    have r0 := move (ink 1) (by decide +kernel) (initial 2) h0 (by decide +kernel)
    refine r0.trans (?_)
    exact move (ink 3) (by decide +kernel) h0 (fun _ _ h => done (spoke_le h))
      (by decide +kernel)

theorem link12 : pair 1 2 := by
  have done : Vertex.Proper full (paint 012132030132) := check_full _ (by decide +kernel)
  refine ⟨_,done,?_,?_⟩
  · have h0 : Vertex.Proper (gap (pos 1)) (paint 010132232130) :=
      check_gap _ _ (by decide +kernel)
    have r0 := move (ink 1) (by decide +kernel) (initial 1) h0 (by decide +kernel)
    refine r0.trans (?_)
    exact move (ink 2) (by decide +kernel) h0 (fun _ _ h => done (spoke_le h))
      (by decide +kernel)
  · have h0 : Vertex.Proper (gap (pos 2)) (paint 012032031032) :=
      check_gap _ _ (by decide +kernel)
    have r0 := move (ink 2) (by decide +kernel) (initial 2) h0 (by decide +kernel)
    refine r0.trans (?_)
    exact move (ink 1) (by decide +kernel) h0 (fun _ _ h => done (spoke_le h))
      (by decide +kernel)

end
end FourColor.Augment.Local.Port.Dual.Flank
