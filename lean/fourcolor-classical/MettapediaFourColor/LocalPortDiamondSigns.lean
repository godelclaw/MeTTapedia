import MettapediaFourColor.LocalPortDiamondTen

/-!
# Two cancellations on the diamond disk
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

def first : Law 8 := [
    (-2, ⟨![true,false,false,true,false,true,false,true], 0,1,5,6,0⟩),
    (2, ⟨![true,false,false,true,false,true,false,true], 0,4,5,6,4⟩),
    (1, ⟨![true,false,false,true,true,false,true,false], 0,1,3,5,0⟩),
    (-1, ⟨![true,false,false,true,true,false,true,false], 0,1,3,7,0⟩),
    (1, ⟨![true,false,false,true,true,false,true,false], 0,1,6,7,0⟩),
    (1, ⟨![true,false,false,true,true,false,true,false], 0,5,6,7,5⟩),
    (-1, ⟨![true,false,false,true,true,false,true,false], 1,3,5,6,2⟩),
    (-1, ⟨![true,false,false,true,true,false,true,false], 3,5,6,7,4⟩),
    (1, ⟨![true,false,true,false,true,false,true,true], 0,1,2,3,0⟩),
    (-1, ⟨![true,false,true,false,true,false,true,true], 0,1,2,5,0⟩),
    (1, ⟨![true,false,true,false,true,false,true,true], 0,1,4,5,0⟩),
    (-1, ⟨![true,false,true,false,true,false,true,true], 0,3,4,5,3⟩),
    (1, ⟨![true,false,true,false,true,false,true,true], 1,2,3,4,1⟩),
    (-1, ⟨![true,false,true,false,true,false,true,true], 2,3,4,5,2⟩)]

def second : Law 8 := [
    (2, ⟨![true,false,false,false,false,true,false,true], 0,1,5,6,0⟩),
    (-1, ⟨![true,false,false,true,true,false,true,false], 0,1,6,7,0⟩),
    (1, ⟨![true,false,false,true,true,false,true,false], 0,5,6,7,5⟩),
    (-1, ⟨![true,false,true,false,false,true,false,true], 0,1,2,3,0⟩),
    (1, ⟨![true,false,true,false,false,true,false,true], 0,1,2,6,0⟩)]

theorem valid_first : Valid first := by decide +kernel
theorem valid_second : Valid second := by decide +kernel

/-- Add all four readings. No symmetry of the exterior is assumed. -/
def joint (l : Law 8) (w : Rim) :=
  weight w l + weight (w ∘ perm 1) l + weight (w ∘ perm 2) l + weight (w ∘ perm 3) l

theorem positive_first : 0 < joint first c3 := by decide +kernel
theorem positive_second : 0 < joint second c7 := by decide +kernel

variable {W : Type} {H : SimpleGraph W} {z : Fin 8 → W}
  {p q : W → Ink} {S : Finset (W → Ink)} {w v : Rim}
variable {l : Law 8}

theorem joint_name (x y : Ink) : joint l (fix x y ∘ w) = joint l w := by
  simp only [joint,Function.comp_assoc,fixed_weight]

theorem total_zero (disk : Divides H z) (cl : Closed H S) (v : Valid l) :
    ∑ p ∈ S, joint l (p ∘ z) = 0 := by
  simp only [joint,Finset.sum_add_distrib,Function.comp_assoc,
    sum_zero disk v cl,sum_zero (order disk 1) v cl,sum_zero (order disk 2) v cl,
    sum_zero (order disk 3) v cl,add_zero]

theorem vanishes (disk : Divides H z) (cl : Closed H S) (v : Valid l)
    (pos : ∀ t, Seen S z t → 0 ≤ joint l t) (h : Seen S z w) :
    joint l w = 0 := by
  obtain ⟨p,hp,s,rfl⟩ := h
  have zero := total_zero (order disk s) cl v
  have nn (q) (hq : q ∈ S) : 0 ≤ joint l (q ∘ z ∘ perm s) :=
    pos _ ⟨q,hq,s,rfl⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg nn).mp zero _ hp

abbrev Right (l : Law 8) (stop : Rim → Prop) (w : Rim) :=
  Proper w → ¬ Fill w → 0 ≤ joint l w ∨ stop w

abbrev One (w : Rim) := Same w c28 ∨ Same w c41
abbrev Two (w : Rim) := Same w c32

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
