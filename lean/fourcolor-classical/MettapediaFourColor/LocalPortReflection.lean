import MettapediaFourColor.LocalPortMomentShort

/-!
# Counting reflected pairs on a hexagon
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Reflection

/-- The two pairs on opposite sides have equal colours, respectively.
The axial sites at 0 and 3 need not agree. -/
def hit (w : Word 6) : ℤ :=
  if w 1 = w 5 ∧ w 2 = w 4 then 1 else 0

def tests : Law 6 := [
    (80, ⟨![true,false,false,true,false,false], 0,2,3,5,0⟩),
    (-12, ⟨![true,false,true,false,false,true], 1,2,3,5,0⟩),
    (-3, ⟨![true,false,true,false,true,false], 0,1,2,3,0⟩),
    (-13, ⟨![true,false,true,false,true,false], 0,1,2,5,0⟩),
    (-11, ⟨![true,false,true,false,true,false], 0,1,4,5,0⟩),
    (-5, ⟨![true,false,true,false,true,false], 0,3,4,5,3⟩),
    (-13, ⟨![true,false,true,false,true,false], 1,2,3,4,1⟩),
    (-11, ⟨![true,false,true,false,true,false], 2,3,4,5,2⟩),
    (8, ⟨![true,false,true,true,false,false], 0,1,3,4,0⟩),
    (16, ⟨![true,false,true,true,true,false], 0,1,2,5,0⟩),
    (20, ⟨![true,true,false,false,true,false], 0,3,4,5,1⟩),
    (8, ⟨![true,true,false,true,false,false], 0,2,3,5,1⟩),
    (16, ⟨![true,true,false,true,false,true], 1,2,3,4,1⟩)]

theorem valid : Valid tests := by decide +kernel

def total (w : Word 6) : ℤ :=
  uniqueAt w 0 + uniqueAt w 1 + uniqueAt w 2 + uniqueAt w 3 + uniqueAt w 4 + uniqueAt w 5

def score (w : Word 6) : ℤ :=
  4 * (42 * hit w - 7 * (uniqueAt w 0 + uniqueAt w 3) + total w)

private theorem checked :
    ∀ x y z t : Ink, let w : Word 6 := ![0,(0,1),x,y,z,t]
    Proper w → Full w → weight w tests = score w := by
  decide +kernel

theorem pointwise {w : Word 6} (h : Proper w) (all : Full w) :
    weight w tests = score w := by
  let t := fix (w 0) (w 1) ∘ w
  obtain ⟨ok,cov,x,y,e⟩ := fixed_word w h all
  have eq : ![0,(0,1),t 2,t 3,t 4,t 5] = t := by
    funext j
    fin_cases j
    · exact x.symm
    · exact y.symm
    all_goals rfl
  have law := checked (t 2) (t 3) (t 4) (t 5)
  dsimp only at law
  rw [eq] at law
  have same : hit t = hit w := by simp only [hit,t,Function.comp_apply,(fix_inj _ _).eq_iff]
  simpa only [fixed_weight,score,same,total,e,t] using law ok cov

end Reflection

end
end FourColor.Augment.Local.Port.Dual.Moment
