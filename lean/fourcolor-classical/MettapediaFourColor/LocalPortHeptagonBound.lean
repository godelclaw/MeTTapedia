import MettapediaFourColor.LocalPortMomentStar

/-!
# A heptagon sends at least its incoming count beyond both neighbours
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Fin.NatCast
namespace Through

/-- A signed test and its reflection about spoke zero. -/
def tests : Law 7 := [
    (-4, ⟨![true,false,true,false,true,true,false], 0,1,2,6, 0⟩),
    (4, ⟨![true,false,true,false,true,true,false], 2,3,4,6, 2⟩),
    (7, ⟨![true,false,true,false,true,false,true], 1,2,3,4, 1⟩),
    (1, ⟨![true,false,true,false,true,false,true], 1,2,3,6, 0⟩),
    (3, ⟨![true,false,true,false,true,false,true], 1,2,5,6, 0⟩),
    (1, ⟨![true,false,true,false,true,false,true], 1,4,5,6, 0⟩),
    (9, ⟨![true,false,true,false,true,false,true], 2,3,4,5, 2⟩),
    (7, ⟨![true,false,true,false,true,false,true], 3,4,5,6, 3⟩),
    (2, ⟨![true,false,true,false,true,false,false], 0,1,2,5, 0⟩),
    (2, ⟨![true,false,true,false,true,false,false], 0,1,4,5, 0⟩),
    (-8, ⟨![true,false,true,false,true,false,false], 2,3,4,5, 2⟩),
    (-6, ⟨![true,false,true,false,false,true,false], 0,1,2,3, 0⟩),
    (-10, ⟨![true,false,true,false,false,true,false], 0,1,2,6, 0⟩),
    (16, ⟨![true,false,true,true,false,false,true], 1,2,4,6, 0⟩),
    (12, ⟨![true,false,false,true,false,false,true], 1,3,4,6, 0⟩),
    (12, ⟨![true,false,false,false,false,true,false], 0,1,5,6, 0⟩),
    (-20, ⟨![true,false,false,false,true,false,false], 0,1,4,5, 0⟩)]

def reflect (d : Probe 7) : Probe 7 :=
  ⟨fun i => d.mask (-i), -d.x, -d.y, -d.u, -d.v, 6-d.start⟩

def reflected : Law 7 := tests.map fun t => (t.1,reflect t.2)

theorem tests_valid : Valid tests := by decide +kernel
theorem reflected_valid : Valid reflected := by decide +kernel

/-- Only openings at the four nonadjacent spokes pay for the input. -/
abbrev Check (w : Word 7) :=
  Proper w → Full w → weight w tests + weight w reflected ≤
    8 * (uniqueAt w 2 + uniqueAt w 3 + uniqueAt w 4 + uniqueAt w 5 - uniqueAt w 0)

set_option maxHeartbeats 1300000 in
-- Four free positions remain after fixing a repeated third colour.
private theorem back : ∀ i j k l : Ink, Check ![0,(0, 1),0,i,j,k,l] := by
  decide +kernel

set_option maxHeartbeats 1300000 in
-- The second branch has three distinct colours at the first three positions.
private theorem across : ∀ i j k l : Ink, Check ![0,(0, 1),(1, 0),i,j,k,l] := by
  decide +kernel

private theorem rename {w : Word 7} (ok : Proper w) (all : Full w)
    (h : Check (fix (w 0) (w 1) ∘ w)) :
    weight w tests + weight w reflected ≤
      8 * (uniqueAt w 2 + uniqueAt w 3 + uniqueAt w 4 + uniqueAt w 5 - uniqueAt w 0) := by
  obtain ⟨g,f,_,_,e⟩ := fixed_word w ok all
  simpa only [fixed_weight,e] using h g f

private theorem initial {w : Word 7} (zero : w 0 = 0) (one : w 1 = (0, 1))
    (two : w 2 = 0 ∨ w 2 = (1, 0)) : Check w := by
  have e : ![0,(0, 1),w 2,w 3,w 4,w 5,w 6] = w := by
    funext j
    fin_cases j
    · exact zero.symm
    · exact one.symm
    all_goals rfl
  suffices Check ![0,(0, 1),w 2,w 3,w 4,w 5,w 6] from e ▸ this
  rcases two with t|t
  · rw [t]; exact back _ _ _ _
  rw [t]; exact across _ _ _ _

private theorem named {w : Word 7} (zero : w 0 = 0) (one : w 1 = (0, 1)) :
    Check w := by
  intro ok
  have no : w 2 ≠ (0, 1) := by simpa only [show (1:Fin 7)+1=2 by decide,one] using (ok 1).symm
  have cases : w 2 = 0 ∨ w 2 = (1, 0) ∨ w 2 = (1, 1) :=
    (show ∀ x : Ink, x ≠ (0, 1) → x = 0 ∨ x = (1, 0) ∨ x = (1, 1) by decide +kernel) _ no
  rcases cases with t|t|t
  · exact initial zero one (.inl t) ok
  · exact initial zero one (.inr t) ok
  intro all
  let f := fix 0 0
  have eq : Check (f ∘ w) := initial (by simp only [Function.comp_apply,zero,f]; decide +kernel)
    (by simp only [Function.comp_apply,one,f]; decide +kernel)
    (.inr (by simp only [Function.comp_apply,t,f]; decide +kernel))
  have cov : Full (f ∘ w) := by
    intro c
    obtain ⟨u,rfl⟩ := fix_surj 0 0 c
    obtain ⟨i,rfl⟩ := all u
    exact ⟨i,rfl⟩
  have h := eq (fun i e => ok i (fix_inj _ _ e)) cov
  simpa only [f,fixed_weight,uniqueAt,Function.comp_apply,(fix_inj 0 0).eq_iff] using h

theorem pointwise (w : Word 7) : Check w := by
  intro ok all
  exact rename ok all (named (fix_first _ _) (fix_next (by simpa using ok 0)))

end Through
end
end FourColor.Augment.Local.Port.Dual.Moment
