import MettapediaFourColor.Sector7Run
import FourColor.Present7Chk111

/-! # Shared fourth-spoke bounds in two existing presentation branches

The original case structure and all other checks are retained. Each
fourth-spoke member consumes the same unrestricted-hat law. Ancestor
proofs derive from Gonthier and Werner's present7.v (CeCILL-B), through
Chris Emery's Lean port; the pinned dependency retains that provenance.
-/

namespace FourColor.Sector7RunCoverage

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

open Sector7Run

theorem fit5906 (sound : RedpartSound theRedpart) :
    Hubcap.SemanticFit 7 p7_5905r
    (Hubcap.one 0 3 <|
     Hubcap.one 1 4 <|
     Hubcap.one 2 3 <|
     Hubcap.one 3 (-2) <|
     Hubcap.one 4 0 <|
     Hubcap.one 5 0 <|
     Hubcap.one 6 2 <|
     Hubcap.nil) := by
  exact ⟨ChargeBound.of_check sound rf7 (by decide +kernel) c7_5906_1,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5906_2,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5906_3,
    fourth_spoke sound (by decide +kernel) (by decide +kernel),
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5906_5,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5906_6,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5906_7, trivial⟩

theorem fit5907 (sound : RedpartSound theRedpart) :
    Hubcap.SemanticFit 7 p7_5905l
    (Hubcap.one 0 3 <|
     Hubcap.one 1 4 <|
     Hubcap.one 2 3 <|
     Hubcap.one 3 (-2) <|
     Hubcap.one 4 0 <|
     Hubcap.one 5 0 <|
     Hubcap.one 6 2 <|
     Hubcap.nil) := by
  exact ⟨ChargeBound.of_check sound rf7 (by decide +kernel) c7_5907_1,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5907_2,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5907_3,
    fourth_spoke sound (by decide +kernel) (by decide +kernel),
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5907_5,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5907_6,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5907_7, trivial⟩

theorem fit5909 (sound : RedpartSound theRedpart) :
    Hubcap.SemanticFit 7 p7_5904l
    (Hubcap.one 0 3 <|
     Hubcap.one 1 4 <|
     Hubcap.one 2 3 <|
     Hubcap.one 3 (-1) <|
     Hubcap.one 4 0 <|
     Hubcap.one 5 0 <|
     Hubcap.one 6 1 <|
     Hubcap.nil) := by
  exact ⟨ChargeBound.of_check sound rf7 (by decide +kernel) c7_5909_1,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5909_2,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5909_3,
    ChargeBound.mono (fourth_spoke sound (by decide +kernel) (by decide +kernel)) (by decide +kernel),
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5909_5,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5909_6,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5909_7, trivial⟩

theorem fit5911 (sound : RedpartSound theRedpart) :
    Hubcap.SemanticFit 7 p7_5903l
    (Hubcap.one 0 3 <|
     Hubcap.one 1 4 <|
     Hubcap.one 2 3 <|
     Hubcap.one 3 (-2) <|
     Hubcap.one 4 0 <|
     Hubcap.one 5 0 <|
     Hubcap.one 6 2 <|
     Hubcap.nil) := by
  exact ⟨ChargeBound.of_check sound rf7 (by decide +kernel) c7_5911_1,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5911_2,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5911_3,
    fourth_spoke sound (by decide +kernel) (by decide +kernel),
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5911_5,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5911_6,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5911_7, trivial⟩

theorem fit5915 (sound : RedpartSound theRedpart) :
    Hubcap.SemanticFit 7 p7_5901l
    (Hubcap.one 0 3 <|
     Hubcap.one 1 4 <|
     Hubcap.one 2 3 <|
     Hubcap.one 3 (-1) <|
     Hubcap.one 4 (-1) <|
     Hubcap.one 5 0 <|
     Hubcap.one 6 2 <|
     Hubcap.nil) := by
  exact ⟨ChargeBound.of_check sound rf7 (by decide +kernel) c7_5915_1,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5915_2,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5915_3,
    ChargeBound.mono (fourth_spoke sound (by decide +kernel) (by decide +kernel)) (by decide +kernel),
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5915_5,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5915_6,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5915_7, trivial⟩

theorem fit5928 (sound : RedpartSound theRedpart) :
    Hubcap.SemanticFit 7 p7_5927r
    (Hubcap.one 0 3 <|
     Hubcap.one 1 5 <|
     Hubcap.one 2 4 <|
     Hubcap.one 3 (-2) <|
     Hubcap.one 4 (-1) <|
     Hubcap.one 5 0 <|
     Hubcap.one 6 1 <|
     Hubcap.nil) := by
  exact ⟨ChargeBound.of_check sound rf7 (by decide +kernel) c7_5928_1,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5928_2,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5928_3,
    fourth_spoke sound (by decide +kernel) (by decide +kernel),
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5928_5,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5928_6,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5928_7, trivial⟩

theorem fit5929 (sound : RedpartSound theRedpart) :
    Hubcap.SemanticFit 7 p7_5927l
    (Hubcap.one 0 3 <|
     Hubcap.one 1 5 <|
     Hubcap.one 2 4 <|
     Hubcap.one 3 (-2) <|
     Hubcap.one 4 (-1) <|
     Hubcap.one 5 0 <|
     Hubcap.one 6 1 <|
     Hubcap.nil) := by
  exact ⟨ChargeBound.of_check sound rf7 (by decide +kernel) c7_5929_1,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5929_2,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5929_3,
    fourth_spoke sound (by decide +kernel) (by decide +kernel),
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5929_5,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5929_6,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5929_7, trivial⟩

theorem fit5933 (sound : RedpartSound theRedpart) :
    Hubcap.SemanticFit 7 p7_5925l
    (Hubcap.one 0 3 <|
     Hubcap.one 1 5 <|
     Hubcap.one 2 4 <|
     Hubcap.one 3 (-2) <|
     Hubcap.one 4 (-1) <|
     Hubcap.one 5 0 <|
     Hubcap.one 6 1 <|
     Hubcap.nil) := by
  exact ⟨ChargeBound.of_check sound rf7 (by decide +kernel) c7_5933_1,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5933_2,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5933_3,
    fourth_spoke sound (by decide +kernel) (by decide +kernel),
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5933_5,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5933_6,
    ChargeBound.of_check sound rf7 (by decide +kernel) c7_5933_7, trivial⟩

theorem s7_step5908 (hred : RedpartSound theRedpart) :
    SucceedsIn q7_5833 p7_5904r := by
  refine succeed_by_split .hat 3 5 false (by decide +kernel) ?_ ?_
  · exact Hubcap.succeeds _ (Hubcap.one 0 3 <|
       Hubcap.one 1 4 <|
       Hubcap.one 2 3 <|
       Hubcap.one 3 (-2) <|
       Hubcap.one 4 0 <|
       Hubcap.one 5 0 <|
       Hubcap.one 6 2 <|
       Hubcap.nil) rfl (by decide +kernel) (by decide +kernel) (fit5907 hred)
  intro _
  exact Hubcap.succeeds _ (Hubcap.one 0 3 <|
     Hubcap.one 1 4 <|
     Hubcap.one 2 3 <|
     Hubcap.one 3 (-2) <|
     Hubcap.one 4 0 <|
     Hubcap.one 5 0 <|
     Hubcap.one 6 2 <|
     Hubcap.nil) rfl (by decide +kernel) (by decide +kernel) (fit5906 hred)

theorem s7_step5910 (hred : RedpartSound theRedpart) :
    SucceedsIn q7_5833 p7_5903r := by
  refine succeed_by_split .hat 1 6 false (by decide +kernel) ?_ ?_
  · exact Hubcap.succeeds _ (Hubcap.one 0 3 <|
       Hubcap.one 1 4 <|
       Hubcap.one 2 3 <|
       Hubcap.one 3 (-1) <|
       Hubcap.one 4 0 <|
       Hubcap.one 5 0 <|
       Hubcap.one 6 1 <|
       Hubcap.nil) rfl (by decide +kernel) (by decide +kernel) (fit5909 hred)
  intro _
  exact s7_step5908 hred

theorem s7_step5912 (hred : RedpartSound theRedpart) :
    SucceedsIn q7_5833 p7_5902r := by
  refine succeed_by_split .spoke 3 7 false (by decide +kernel) ?_ ?_
  · exact Hubcap.succeeds _ (Hubcap.one 0 3 <|
       Hubcap.one 1 4 <|
       Hubcap.one 2 3 <|
       Hubcap.one 3 (-2) <|
       Hubcap.one 4 0 <|
       Hubcap.one 5 0 <|
       Hubcap.one 6 2 <|
       Hubcap.nil) rfl (by decide +kernel) (by decide +kernel) (fit5911 hred)
  intro _
  exact s7_step5910 hred

theorem s7_step5914 (hred : RedpartSound theRedpart) :
    SucceedsIn q7_5833 p7_5901r := by
  refine succeed_by_split .spoke 4 6 true (by decide +kernel) ?_ ?_
  · exact succeed_by_hubcap7 hred
      (Hubcap.one 0 3 <|
       Hubcap.one 1 4 <|
       Hubcap.one 2 3 <|
       Hubcap.one 3 (-3) <|
       Hubcap.one 4 0 <|
       Hubcap.one 5 0 <|
       Hubcap.one 6 2 <|
       Hubcap.nil)
      rfl (by decide +kernel) (by decide +kernel) f7_5913
  intro _
  exact s7_step5912 hred

theorem s7_step5916 (hred : RedpartSound theRedpart) :
    SucceedsIn q7_5833 p7_5900r := by
  refine succeed_by_split .spoke 4 7 false (by decide +kernel) ?_ ?_
  · exact Hubcap.succeeds _ (Hubcap.one 0 3 <|
       Hubcap.one 1 4 <|
       Hubcap.one 2 3 <|
       Hubcap.one 3 (-1) <|
       Hubcap.one 4 (-1) <|
       Hubcap.one 5 0 <|
       Hubcap.one 6 2 <|
       Hubcap.nil) rfl (by decide +kernel) (by decide +kernel) (fit5915 hred)
  intro _
  exact s7_step5914 hred

theorem s7_step5918 (hred : RedpartSound theRedpart) :
    SucceedsIn q7_5833 p7_5898r := by
  refine succeed_by_split .spoke 5 6 false (by decide +kernel) ?_ ?_
  · exact succeed_by_hubcap7 hred
      (Hubcap.one 0 3 <|
       Hubcap.one 1 4 <|
       Hubcap.one 2 3 <|
       Hubcap.one 3 (-1) <|
       Hubcap.one 4 0 <|
       Hubcap.one 5 (-1) <|
       Hubcap.one 6 2 <|
       Hubcap.nil)
      rfl (by decide +kernel) (by decide +kernel) f7_5917
  intro _
  refine succeed_by_split .hat 6 5 true (by decide +kernel) ?_ ?_
  · exact succeed_by_reducibility hred (by decide +kernel)
  intro _
  exact s7_step5916 hred

theorem s7_step5930 (hred : RedpartSound theRedpart) :
    SucceedsIn q7_5831 p7_5926r := by
  refine succeed_by_split .hat 5 5 false (by decide +kernel) ?_ ?_
  · exact Hubcap.succeeds _ (Hubcap.one 0 3 <|
       Hubcap.one 1 5 <|
       Hubcap.one 2 4 <|
       Hubcap.one 3 (-2) <|
       Hubcap.one 4 (-1) <|
       Hubcap.one 5 0 <|
       Hubcap.one 6 1 <|
       Hubcap.nil) rfl (by decide +kernel) (by decide +kernel) (fit5929 hred)
  intro _
  exact Hubcap.succeeds _ (Hubcap.one 0 3 <|
     Hubcap.one 1 5 <|
     Hubcap.one 2 4 <|
     Hubcap.one 3 (-2) <|
     Hubcap.one 4 (-1) <|
     Hubcap.one 5 0 <|
     Hubcap.one 6 1 <|
     Hubcap.nil) rfl (by decide +kernel) (by decide +kernel) (fit5928 hred)

theorem s7_step5932 (hred : RedpartSound theRedpart) :
    SucceedsIn q7_5831 p7_5925r := by
  refine succeed_by_split .spoke 4 6 true (by decide +kernel) ?_ ?_
  · exact succeed_by_hubcap7 hred
      (Hubcap.one 0 3 <|
       Hubcap.one 1 5 <|
       Hubcap.one 2 4 <|
       Hubcap.one 3 (-3) <|
       Hubcap.one 4 0 <|
       Hubcap.one 5 0 <|
       Hubcap.one 6 1 <|
       Hubcap.nil)
      rfl (by decide +kernel) (by decide +kernel) f7_5931
  intro _
  exact s7_step5930 hred

theorem s7_step5934 (hred : RedpartSound theRedpart) :
    SucceedsIn q7_5831 p7_5924r := by
  refine succeed_by_split .spoke 4 7 false (by decide +kernel) ?_ ?_
  · exact Hubcap.succeeds _ (Hubcap.one 0 3 <|
       Hubcap.one 1 5 <|
       Hubcap.one 2 4 <|
       Hubcap.one 3 (-2) <|
       Hubcap.one 4 (-1) <|
       Hubcap.one 5 0 <|
       Hubcap.one 6 1 <|
       Hubcap.nil) rfl (by decide +kernel) (by decide +kernel) (fit5933 hred)
  intro _
  exact s7_step5932 hred

theorem s7_step5936 (hred : RedpartSound theRedpart) :
    SucceedsIn q7_5831 p7_5922r := by
  refine succeed_by_split .spoke 5 6 false (by decide +kernel) ?_ ?_
  · exact succeed_by_hubcap7 hred
      (Hubcap.one 0 3 <|
       Hubcap.one 1 5 <|
       Hubcap.one 2 4 <|
       Hubcap.one 3 (-2) <|
       Hubcap.one 4 0 <|
       Hubcap.one 5 (-1) <|
       Hubcap.one 6 1 <|
       Hubcap.nil)
      rfl (by decide +kernel) (by decide +kernel) f7_5935
  intro _
  refine succeed_by_split .hat 6 5 true (by decide +kernel) ?_ ?_
  · exact succeed_by_reducibility hred (by decide +kernel)
  intro _
  exact s7_step5934 hred

end FourColor.Sector7RunCoverage
