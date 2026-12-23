import MettapediaFourColor.LocalPortDoubleTest

/-!
# Four cut requests for the double tie

Three incoming words need exchanges. Only the return at 5
in the first request at 21012121 needs a second cut.
-/
namespace FourColor.Augment.Local.Port.Wheel.Fan.Tie.Double
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink band)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

theorem second : DiskReaches Able (digits 01012101) := by
  refine directed (a := ink 3) (i := 1)
    (choices := [digits 01021202,digits 01312101,digits 01321231]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro t h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact direct 13230 (by decide +kernel)
  · exact direct 32020 (by decide +kernel)
  exact direct 03213 (by decide +kernel)

theorem both : DiskReaches Able (digits 21012121) := by
  refine directed (a := ink 2) (i := 0)
    (choices := [digits 01230303,digits 01210303,digits 01012101,digits 01012121])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro t h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact direct 12302 (by decide +kernel)
  · exact direct 12302 (by decide +kernel)
  · exact second
  exact direct 02323 (by decide +kernel)

theorem neither : DiskReaches Able (digits 31013121) := by
  refine directed (a := ink 3) (i := 0)
    (choices := [digits 01320212,digits 01010121,digits 01013121]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro t h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact direct 03213 (by decide +kernel)
  · exact direct 02323 (by decide +kernel)
  exact direct 03232 (by decide +kernel)

theorem across : DiskReaches Able (digits 21032321) := by
  refine directed (a := ink 2) (i := 5)
    (choices := [digits 01032303,digits 01212101,digits 01230101,digits 01230321])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro t h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact direct 12320 (by decide +kernel)
  · exact direct 23030 (by decide +kernel)
  · exact direct 32012 (by decide +kernel)
  exact direct 02312 (by decide +kernel)

end
end FourColor.Augment.Local.Port.Wheel.Fan.Tie.Double
