import MettapediaFourColor.LocalPortMomentTriangle

/-!
# A signed identity for two pentagons meeting a hexagon

Each summand tests one binary boundary word and two pairs of positions.
Its reflection exchanges the pentagons. For a stalled word their total
is four times the excess of the two flank counts over three copies of
the count at the common edge. This finite identity involves only the
seven boundary slots and the three interior colours.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace Triangle
open Fin.NatCast

def tests : Law 7 := [
    (-6, ⟨![true,false,true,false,true,false,true], 1,2,3,4, 1⟩),
    (-18, ⟨![true,false,true,false,true,false,true], 2,3,4,5, 2⟩),
    (18, ⟨![true,false,true,false,true,false,true], 3,4,5,6, 3⟩),
    (-21, ⟨![true,false,true,false,true,false,false], 0,1,2,5, 0⟩),
    (-1, ⟨![true,false,true,false,true,false,false], 0,3,4,5, 3⟩),
    (12, ⟨![true,false,true,false,true,false,false], 1,2,3,4, 1⟩),
    (6, ⟨![true,false,true,false,true,true,false], 1,2,3,4, 1⟩),
    (5, ⟨![true,false,true,false,false,true,false], 0,1,2,3, 0⟩),
    (17, ⟨![true,false,true,false,false,true,false], 0,1,5,6, 0⟩),
    (1, ⟨![true,false,true,false,false,true,false], 0,3,5,6, 4⟩),
    (-2, ⟨![true,false,true,false,false,false,true], 1,2,3,6, 0⟩),
    (-4, ⟨![true,false,true,true,false,true,false], 0,1,5,6, 0⟩),
    (24, ⟨![true,false,true,true,false,false,false], 0,1,2,4, 0⟩),
    (6, ⟨![true,false,true,true,false,false,true], 1,2,4,6, 0⟩),
    (-8, ⟨![true,true,true,false,false,true,false], 0,3,5,6, 2⟩),
    (3, ⟨![true,false,false,true,false,true,false], 0,1,3,6, 0⟩),
    (-4, ⟨![true,false,false,true,false,true,false], 0,1,5,6, 0⟩),
    (2, ⟨![true,false,false,true,false,true,false], 0,4,5,6, 4⟩),
    (-3, ⟨![true,false,false,true,false,true,false], 1,3,4,5, 2⟩),
    (-7, ⟨![true,true,false,true,false,true,false], 0,2,5,6, 1⟩),
    (-18, ⟨![true,true,false,true,false,true,false], 2,3,4,5, 2⟩),
    (8, ⟨![true,false,true,true,true,false,false], 0,1,2,5, 0⟩),
    (12, ⟨![true,false,false,false,true,true,false], 0,1,4,6, 0⟩),
    (-44, ⟨![true,false,false,false,false,true,false], 0,1,5,6, 0⟩)]

def mirror (d : Probe 7) : Probe 7 :=
  ⟨fun i => d.mask (4-i) == d.mask 4, 4-d.x, 4-d.y, 4-d.u, 4-d.v, 3-d.start⟩

def reflected : Law 7 := tests.map fun t => (t.1,mirror t.2)

theorem tests_valid : Valid tests := by decide +kernel
theorem reflected_valid : Valid reflected := by decide +kernel

abbrev Check (w : Rim) :=
  Proper w → Stalled w → weight w tests + weight w reflected =
    4 * (tally w .left + tally w .right - 3 * tally w .pair)

set_option maxHeartbeats 1300000 in
-- Check the four remaining positions after starting with a repetition.
private theorem back : ∀ i j k l : Ink, Check ![0,(0,1),0,i,j,k,l] := by
  decide +kernel

set_option maxHeartbeats 1300000 in
-- Check the remaining four positions when the first three names are distinct.
private theorem across : ∀ i j k l : Ink, Check ![0,(0,1),(1,0),i,j,k,l] := by
  decide +kernel

private theorem rename {w : Rim} (x y : Ink) (h : Check (fix x y ∘ w)) : Check w := by
  intro ok stall
  have v := h (fun i eq => ok i (fix_inj _ _ eq)) (stalled_fix _ _ stall)
  simpa only [fixed_weight,tally_fix] using v

private theorem initial {w : Rim} (zero : w 0 = 0) (one : w 1 = (0, 1))
    (two : w 2 = 0 ∨ w 2 = (1, 0)) : Check w := by
  have e : ![0,(0,1),w 2,w 3,w 4,w 5,w 6] = w := by
    funext j
    fin_cases j
    · exact zero.symm
    · exact one.symm
    all_goals rfl
  suffices Check ![0,(0,1),w 2,w 3,w 4,w 5,w 6] from e ▸ this
  rcases two with t|t
  · rw [t]; exact back _ _ _ _
  rw [t]; exact across _ _ _ _

private theorem named {w : Rim} (zero : w 0 = 0) (one : w 1 = (0, 1)) :
    Check w := by
  intro ok
  have no : w 2 ≠ (0,1) := by simpa only [show (1:Fin 7)+1=2 by decide,one] using (ok 1).symm
  have cases : w 2 = 0 ∨ w 2 = (1, 0) ∨ w 2 = (1,1) :=
    (show ∀ x : Ink, x ≠ (0,1) → x = 0 ∨ x = (1, 0) ∨ x = (1,1) by decide +kernel) _ no
  rcases cases with t|t|t
  · exact initial zero one (.inl t) ok
  · exact initial zero one (.inr t) ok
  refine rename 0 0 (initial ?_ ?_ (.inr ?_)) ok
  · simp only [Function.comp_apply,zero]; decide +kernel
  · simp only [Function.comp_apply,one]; decide +kernel
  simp only [Function.comp_apply,t]; decide +kernel

theorem pointwise (w : Rim) : Check w := by
  intro ok
  exact rename (w 0) (w 1)
    (named (fix_first _ _) (fix_next (by simpa using ok 0))) ok

variable {W : Type} {H : SimpleGraph W} {S : Finset (W → Ink)} {z : Fin 7 → W}

def ways (S : Finset (W → Ink)) (z : Fin 7 → W) (d : Gap) : ℤ :=
  ∑ p ∈ S, tally (p ∘ z) d

theorem flanks (disk : Divides H z) (cl : Closed H S)
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (stall : ∀ p ∈ S, Stalled (p ∘ z)) :
    ways S z .left + ways S z .right = 3 * ways S z .pair := by
  have h := Finset.sum_congr (s₁ := S) rfl
    (fun p hp => pointwise (p ∘ z) (rim p hp) (stall p hp))
  rw [Finset.sum_add_distrib,sum_zero disk tests_valid cl,sum_zero disk reflected_valid cl,
    ← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at h
  unfold ways
  omega

end Triangle
end
end FourColor.Augment.Local.Port.Dual.Moment
