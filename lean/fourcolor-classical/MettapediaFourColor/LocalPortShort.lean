import MettapediaFourColor.LocalPortOptions

/-!
# Mixed pentagonal wheels

Number the perimeter from the seam before the first pentagonal petal.
Contract that position and alternate seams after the initial gap.
The following two free positions serve to name the palette. Eight
normalized entries require cuts, the others have direct fillings.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open Crown (ink band)

namespace Rim56666

def shell : Layout 0 9 := ⟨![1, 2, 2, 2, 2], ![0, 1, 3, 5, 7]⟩
def pick : Set (Index 0) := {i | i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4}

private theorem chosen (i) : i ∈ pick ↔ i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 := Iff.rfl

theorem order : shell.Ordered := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  constructor
  · have inj : ∀ i j : shell.Owner, shell.place i = shell.place j → i = j := by decide +kernel
    exact fun {i j} => inj i j
  · unfold Function.Surjective
    decide +kernel

theorem allowed : shell.Allowed pick := by
  unfold Layout.Allowed
  simp only [chosen]
  decide +kernel

private theorem stage012010101 : Reaches shell.Ready (digits 012010101) := by
  refine singleCut (a := ink 3) (i := 0)
    (choices := [digits 012010102, digits 012010202, digits 012020202, digits 012313131])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact stop ⟨ink 0,band 23231,by decide +kernel⟩
  · exact stop ⟨ink 0,band 23213,by decide +kernel⟩
  · exact stop ⟨ink 0,band 23131,by decide +kernel⟩
  · exact stop ⟨ink 1,band 30202,by decide +kernel⟩

private theorem stage012010303 : Reaches shell.Ready (digits 012010303) := by
  refine singleCut (a := ink 1) (i := 1)
    (choices := [digits 012010202, digits 012010302, digits 012101313])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact stop ⟨ink 0,band 23213,by decide +kernel⟩
  · exact stop ⟨ink 0,band 23213,by decide +kernel⟩
  · exact stop ⟨ink 1,band 30202,by decide +kernel⟩

private theorem stage012121202 : Reaches shell.Ready (digits 012121202) := by
  refine singleCut (a := ink 1) (i := 6)
    (choices := [digits 012020202, digits 012121212, digits 012121302, digits 012130302])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact stop ⟨ink 0,band 23131,by decide +kernel⟩
  · exact stop ⟨ink 1,band 20303,by decide +kernel⟩
  · exact stop ⟨ink 1,band 20323,by decide +kernel⟩
  · exact stop ⟨ink 0,band 23213,by decide +kernel⟩

private theorem stage012121201 : Reaches shell.Ready (digits 012121201) := by
  refine singleCut (a := ink 3) (i := 0)
    (choices := [digits 012121231, digits 012121202])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact stop ⟨ink 1,band 30302,by decide +kernel⟩
  · exact stage012121202

private theorem stage012020201 : Reaches shell.Ready (digits 012020201) := by
  refine singleCut (a := ink 1) (i := 1)
    (choices := [digits 012020301, digits 012030301, digits 012121201])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact stop ⟨ink 0,band 23123,by decide +kernel⟩
  · exact stop ⟨ink 0,band 23213,by decide +kernel⟩
  · exact stage012121201

theorem solve : shell.Solves pick := by
  apply shell.normalized pick
  · unfold Layout.Mark
    simp only [chosen]
    decide +kernel
  · unfold Layout.Mark
    simp only [chosen]
    decide +kernel
  intro w _ok e one two
  have shape : w = ![0, ink 1, ink 2, 0, w 4, 0, w 6, 0, w 8] := by
    funext j
    fin_cases j
    · exact (e 0).mpr (by simp only [chosen]; decide +kernel)
    · exact one
    · exact two
    · exact (e 3).mpr (by simp only [chosen]; decide +kernel)
    · rfl
    · exact (e 5).mpr (by simp only [chosen]; decide +kernel)
    · rfl
    · exact (e 7).mpr (by simp only [chosen]; decide +kernel)
    · rfl
  have check : ∀ x y z : Ink, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      shell.Options ![0, ink 1, ink 2, 0, x, 0, y, 0, z]
        [023213, 023121, 023231, 023123, 023131] [012010101, 012010303, 012020201] := by
    decide +kernel
  rw [shape]
  refine @Layout.options _ _ shell _ _ _ (check (w 4) (w 6) (w 8) ?_ ?_ ?_) ?_
  · exact mt (e 4).mp (by simp only [chosen]; decide +kernel)
  · exact mt (e 6).mp (by simp only [chosen]; decide +kernel)
  · exact mt (e 8).mp (by simp only [chosen]; decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact stage012010101
  · exact stage012010303
  · exact stage012020201

end Rim56666

namespace Rim56566

def shell : Layout 0 8 := ⟨![1, 2, 1, 2, 2], ![0, 1, 3, 4, 6]⟩
def pick : Set (Index 0) := {i | i = 0 ∨ i = 3 ∨ i = 4}

private theorem chosen (i) : i ∈ pick ↔ i = 0 ∨ i = 3 ∨ i = 4 := Iff.rfl

theorem order : shell.Ordered := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  constructor
  · have inj : ∀ i j : shell.Owner, shell.place i = shell.place j → i = j := by decide +kernel
    exact fun {i j} => inj i j
  · unfold Function.Surjective
    decide +kernel

theorem allowed : shell.Allowed pick := by
  unfold Layout.Allowed
  simp only [chosen]
  decide +kernel

private theorem stage01210303 : Reaches shell.Ready (digits 01210303) := by
  refine singleCut (a := ink 2) (i := 1)
    (choices := [digits 01010303, digits 01012303, digits 01230101, digits 01032123])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact stop ⟨ink 0,band 32312,by decide +kernel⟩
  · exact stop ⟨ink 0,band 32312,by decide +kernel⟩
  · exact stop ⟨ink 1,band 30232,by decide +kernel⟩
  · exact stop ⟨ink 0,band 32131,by decide +kernel⟩

private theorem stage01231303 : Reaches shell.Ready (digits 01231303) := by
  refine singleCut (a := ink 1) (i := 4)
    (choices := [digits 01230303, digits 01231203, digits 01231212])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact stop ⟨ink 3,band 20121,by decide +kernel⟩
  · exact stop ⟨ink 1,band 30232,by decide +kernel⟩
  · exact stop ⟨ink 1,band 20203,by decide +kernel⟩

private theorem stage01231301 : Reaches shell.Ready (digits 01231301) := by
  refine singleCut (a := ink 2) (i := 5)
    (choices := [digits 01213101, digits 01231321, digits 01231303])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact stop ⟨ink 1,band 23023,by decide +kernel⟩
  · exact stop ⟨ink 1,band 20203,by decide +kernel⟩
  · exact stage01231303

private theorem stage01230301 : Reaches shell.Ready (digits 01230301) := by
  refine singleCut (a := ink 1) (i := 1)
    (choices := [digits 01230201, digits 01231301])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact stop ⟨ink 1,band 30232,by decide +kernel⟩
  · exact stage01231301

theorem solve : shell.Solves pick := by
  apply shell.normalized pick
  · unfold Layout.Mark
    simp only [chosen]
    decide +kernel
  · unfold Layout.Mark
    simp only [chosen]
    decide +kernel
  intro w ok e one two
  have shape : w = ![0, ink 1, ink 2, w 3, 0, w 5, 0, w 7] := by
    funext j
    fin_cases j
    · exact (e 0).mpr (by simp only [chosen]; decide +kernel)
    · exact one
    · exact two
    · rfl
    · exact (e 4).mpr (by simp only [chosen]; decide +kernel)
    · rfl
    · exact (e 6).mpr (by simp only [chosen]; decide +kernel)
    · rfl
  have check : ∀ x y z : Ink, x ≠ 0 → y ≠ 0 → z ≠ 0 → ink 2 ≠ x →
      shell.Options ![0, ink 1, ink 2, x, 0, y, 0, z]
        [130232, 023213, 320121, 023231, 230131] [01210303, 01230301] := by
    decide +kernel
  rw [shape]
  refine @Layout.options _ _ shell _ _ _ (check (w 3) (w 5) (w 7) ?_ ?_ ?_ ?_) ?_
  · exact mt (e 3).mp (by simp only [chosen]; decide +kernel)
  · exact mt (e 5).mp (by simp only [chosen]; decide +kernel)
  · exact mt (e 7).mp (by simp only [chosen]; decide +kernel)
  · rw [← two]
    exact ok 2
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact stage01210303
  · exact stage01230301

end Rim56566

namespace Rim55566

def shell : Layout 0 7 := ⟨![1, 1, 1, 2, 2], ![0, 1, 2, 3, 5]⟩
def pick : Set (Index 0) := {i | i = 0 ∨ i = 3 ∨ i = 4}

private theorem chosen (i) : i ∈ pick ↔ i = 0 ∨ i = 3 ∨ i = 4 := Iff.rfl

theorem order : shell.Ordered := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  constructor
  · have inj : ∀ i j : shell.Owner, shell.place i = shell.place j → i = j := by decide +kernel
    exact fun {i j} => inj i j
  · unfold Function.Surjective
    decide +kernel

theorem allowed : shell.Allowed pick := by
  unfold Layout.Allowed
  simp only [chosen]
  decide +kernel

private theorem stage0121202 : Reaches shell.Ready (digits 0121202) := by
  refine singleCut (a := ink 1) (i := 3)
    (choices := [digits 0120202, digits 0121212, digits 0121302])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact stop ⟨ink 0,band 23131,by decide +kernel⟩
  · exact stop ⟨ink 1,band 20303,by decide +kernel⟩
  · exact stop ⟨ink 1,band 20323,by decide +kernel⟩

private theorem stage0121201 : Reaches shell.Ready (digits 0121201) := by
  refine singleCut (a := ink 3) (i := 0)
    (choices := [digits 0121231, digits 0121202])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact stop ⟨ink 1,band 30302,by decide +kernel⟩
  · exact stage0121202

private theorem stage0120201 : Reaches shell.Ready (digits 0120201) := by
  refine singleCut (a := ink 1) (i := 1)
    (choices := [digits 0120301, digits 0121201])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact stop ⟨ink 1,band 20323,by decide +kernel⟩
  · exact stage0121201

theorem solve : shell.Solves pick := by
  apply shell.normalized pick
  · unfold Layout.Mark
    simp only [chosen]
    decide +kernel
  · unfold Layout.Mark
    simp only [chosen]
    decide +kernel
  intro w _ok e one two
  have shape : w = ![0, ink 1, ink 2, 0, w 4, 0, w 6] := by
    funext j
    fin_cases j
    · exact (e 0).mpr (by simp only [chosen]; decide +kernel)
    · exact one
    · exact two
    · exact (e 3).mpr (by simp only [chosen]; decide +kernel)
    · rfl
    · exact (e 5).mpr (by simp only [chosen]; decide +kernel)
    · rfl
  have check : ∀ x y : Ink, x ≠ 0 → y ≠ 0 →
      shell.Options ![0, ink 1, ink 2, 0, x, 0, y]
        [120323, 023131, 023121] [0120201] := by
    decide +kernel
  rw [shape]
  refine @Layout.options _ _ shell _ _ _ (check (w 4) (w 6) ?_ ?_) ?_
  · exact mt (e 4).mp (by simp only [chosen]; decide +kernel)
  · exact mt (e 6).mp (by simp only [chosen]; decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  · exact stage0120201

end Rim55566

namespace Rim56556

def shell : Layout 0 7 := ⟨![1, 2, 1, 1, 2], ![0, 1, 3, 4, 5]⟩
def pick : Set (Index 0) := {i | i = 0 ∨ i = 2 ∨ i = 4}

private theorem chosen (i) : i ∈ pick ↔ i = 0 ∨ i = 2 ∨ i = 4 := Iff.rfl

theorem order : shell.Ordered := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  constructor
  · have inj : ∀ i j : shell.Owner, shell.place i = shell.place j → i = j := by decide +kernel
    exact fun {i j} => inj i j
  · unfold Function.Surjective
    decide +kernel

theorem allowed : shell.Allowed pick := by
  unfold Layout.Allowed
  simp only [chosen]
  decide +kernel

private theorem stage0120101 : Reaches shell.Ready (digits 0120101) := by
  refine singleCut (a := ink 2) (i := 1)
    (choices := [digits 0102101, digits 0120303, digits 0120301])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact stop ⟨ink 1,band 23023,by decide +kernel⟩
  · exact stop ⟨ink 0,band 23121,by decide +kernel⟩
  · exact stop ⟨ink 0,band 23213,by decide +kernel⟩

private theorem stage0121201 : Reaches shell.Ready (digits 0121201) := by
  refine singleCut (a := ink 2) (i := 0)
    (choices := [digits 0101021, digits 0101201, digits 0123203])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact stop ⟨ink 0,band 23213,by decide +kernel⟩
  · exact stop ⟨ink 0,band 32312,by decide +kernel⟩
  · exact stop ⟨ink 2,band 30131,by decide +kernel⟩

private theorem stage0120201 : Reaches shell.Ready (digits 0120201) := by
  refine singleCut (a := ink 1) (i := 1)
    (choices := [digits 0120301, digits 0121201])
    ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact stop ⟨ink 0,band 23213,by decide +kernel⟩
  · exact stage0121201

theorem solve : shell.Solves pick := by
  apply shell.normalized pick
  · unfold Layout.Mark
    simp only [chosen]
    decide +kernel
  · unfold Layout.Mark
    simp only [chosen]
    decide +kernel
  intro w _ok e one two
  have shape : w = ![0, ink 1, ink 2, 0, w 4, 0, w 6] := by
    funext j
    fin_cases j
    · exact (e 0).mpr (by simp only [chosen]; decide +kernel)
    · exact one
    · exact two
    · exact (e 3).mpr (by simp only [chosen]; decide +kernel)
    · rfl
    · exact (e 5).mpr (by simp only [chosen]; decide +kernel)
    · rfl
  have check : ∀ x y : Ink, x ≠ 0 → y ≠ 0 →
      shell.Options ![0, ink 1, ink 2, 0, x, 0, y]
        [023213, 023131, 023231, 023121] [0120101, 0120201] := by
    decide +kernel
  rw [shape]
  refine @Layout.options _ _ shell _ _ _ (check (w 4) (w 6) ?_ ?_) ?_
  · exact mt (e 4).mp (by simp only [chosen]; decide +kernel)
  · exact mt (e 6).mp (by simp only [chosen]; decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact stage0120101
  · exact stage0120201

end Rim56556

namespace Rim55555

def shell : Layout 0 5 := ⟨![1, 1, 1, 1, 1], ![0, 1, 2, 3, 4]⟩
def pick : Set (Index 0) := {i | i = 0 ∨ i = 3}

private theorem chosen (i) : i ∈ pick ↔ i = 0 ∨ i = 3 := Iff.rfl

theorem order : shell.Ordered := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  constructor
  · have inj : ∀ i j : shell.Owner, shell.place i = shell.place j → i = j := by decide +kernel
    exact fun {i j} => inj i j
  · unfold Function.Surjective
    decide +kernel

theorem allowed : shell.Allowed pick := by
  unfold Layout.Allowed
  simp only [chosen]
  decide +kernel

theorem solve : shell.Solves pick := by
  apply shell.normalized pick
  · unfold Layout.Mark
    simp only [chosen]
    decide +kernel
  · unfold Layout.Mark
    simp only [chosen]
    decide +kernel
  intro w _ok e one two
  have shape : w = ![0, ink 1, ink 2, 0, w 4] := by
    funext j
    fin_cases j
    · exact (e 0).mpr (by simp only [chosen]; decide +kernel)
    · exact one
    · exact two
    · exact (e 3).mpr (by simp only [chosen]; decide +kernel)
    · rfl
  have check : ∀ x : Ink, x ≠ 0 →
      shell.Quick ![0, ink 1, ink 2, 0, x]
        [023121, 023123, 023131] := by
    decide +kernel
  rw [shape]
  refine @Layout.quick _ _ shell _ _ (check (w 4) ?_)
  · exact mt (e 4).mp (by simp only [chosen]; decide +kernel)

end Rim55555

end
end FourColor.Augment.Local.Port.Wheel
