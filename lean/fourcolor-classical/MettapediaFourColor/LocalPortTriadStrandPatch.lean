import MettapediaFourColor.LocalPortTriadStrandMatch

/-!
# Two overlapping cuts in the first thirty-one positions
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore Gram
namespace Strand
open Port.Dual Binary.Restore
namespace Patch

def west (i : ℕ) : Bool := [0,1,2,3,6,8,9,10,17,18,20,21,23,30].contains i

def east (i : ℕ) : Bool := [0,2,3,4,8,9,10,12,18,20,21,23,24,26].contains i

def fixed (i : ℕ) (u : Ink) : Ink :=
  if i = 0 then 0 else
    u + (if west i then (0,1) else 0) + (if east i then (1,1) else 0)

theorem remote {i : ℕ} (h : 30 < i) (u : Ink) :
    west i = false ∧ east i = false ∧ fixed i u = u := by
  have large : ∀ j ∈ ([0,1,2,3,6,8,9,10,17,18,20,21,23,30] : List ℕ), j ≤ 30 :=
    by decide +kernel
  have other : ∀ j ∈ ([0,2,3,4,8,9,10,12,18,20,21,23,24,26] : List ℕ), j ≤ 30 :=
    by decide +kernel
  have a : west i = false := by
    unfold west
    simp only [Bool.eq_false_iff]
    exact fun e => (large _ (List.contains_iff_mem.mp e)).not_gt h
  have b : east i = false := by
    unfold east
    simp only [Bool.eq_false_iff]
    exact fun e => (other _ (List.contains_iff_mem.mp e)).not_gt h
  exact ⟨a,b,by simp [fixed,a,b,show i ≠ 0 by omega]⟩

theorem quiet {W : Type} {a b c : W → W → Trit} {i j : W} {L R : W → Bool} {v q : W → Ink}
    (l : L i = L j) (r : R i = R j) (i0 : v i = q i) (j0 : v j = q j)
    (read : b i j = hue q i j) (good : q i ≠ q j) : Match a b c L R v i j := by
  refine ⟨fun _ => l,fun _ => r,?_⟩
  have inv : ∀ s t : Ink, s ≠ t → s + t = dye (tint (s+t)) := by decide +kernel
  simpa only [i0,j0,splice,trim,ite_true,l,r,add_zero,read,hue]
    using inv _ _ good

end Patch

end Strand

end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
