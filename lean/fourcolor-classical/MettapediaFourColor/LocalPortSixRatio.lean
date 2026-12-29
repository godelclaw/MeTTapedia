import MettapediaFourColor.LocalPortMomentShort

/-!
# A missing opening determines the ratios on a hexagon

Write Xᵢ for the number of fields in which position i alone has its
colour. When all fields use all four colours and X₀ vanishes, only
thirteen rim patterns remain up to renaming. On these words the two
differences X₂ − X₃ and X₂ − X₄ are sums of cancelling signs.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Hex
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section

def third : Law 6 := [
    (-2, ⟨![true,true,true,false,true,false], 0,3,4,5, 2⟩),
    (3, ⟨![true,false,true,true,true,false], 0,1,2,5, 0⟩),
    (1, ⟨![true,false,true,true,false,false], 0,1,2,4, 0⟩),
    (1, ⟨![true,true,false,true,true,false], 0,2,3,5, 1⟩),
    (-3, ⟨![true,false,false,true,false,true], 1,3,4,5, 2⟩),
    (-1, ⟨![true,true,false,false,true,false], 0,2,4,5, 1⟩)]

def fourth : Law 6 := [
    (1, ⟨![true,false,true,false,true,false], 0,1,2,3, 0⟩),
    (1, ⟨![true,false,true,false,true,false], 0,1,2,5, 0⟩),
    (-1, ⟨![true,false,true,false,true,false], 0,3,4,5, 3⟩),
    (-1, ⟨![true,false,false,true,false,true], 1,3,4,5, 2⟩),
    (1, ⟨![true,true,false,true,false,false], 0,2,3,4, 1⟩)]

theorem thirds : Valid third := by decide +kernel
theorem fourths : Valid fourth := by decide +kernel

private theorem fixed :
    ∀ x y z t : Ink, let w : Word 6 := ![0,(0,1),x,y,z,t]
    Proper w → Full w → uniqueAt w 0 = 0 →
    weight w third = uniqueAt w 2 - uniqueAt w 3 ∧
    weight w fourth = uniqueAt w 2 - uniqueAt w 4 ∧
    0 < uniqueAt w 1 + uniqueAt w 3 + uniqueAt w 4 + uniqueAt w 5 := by
  decide +kernel

theorem differences {w : Word 6} (h : Proper w) (all : Full w)
    (miss : uniqueAt w 0 = 0) :
    weight w third = uniqueAt w 2 - uniqueAt w 3 ∧
    weight w fourth = uniqueAt w 2 - uniqueAt w 4 ∧
    0 < uniqueAt w 1 + uniqueAt w 3 + uniqueAt w 4 + uniqueAt w 5 := by
  let t := fix (w 0) (w 1) ∘ w
  obtain ⟨ok,cov,x,y,e⟩ := fixed_word w h all
  have eq : ![0,(0,1),t 2,t 3,t 4,t 5] = t := by
    funext j
    fin_cases j
    exacts [x.symm,y.symm,rfl,rfl,rfl,rfl]
  have law := fixed (t 2) (t 3) (t 4) (t 5)
  dsimp only at law
  rw [eq] at law
  simpa only [t,fixed_weight,e] using law ok cov ((e _).trans miss)

end
end FourColor.Augment.Local.Port.Dual.Moment.Hex
