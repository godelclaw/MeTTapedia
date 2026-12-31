import MettapediaFourColor.HexLayerFind
import MettapediaFourColor.HexLayerChord

/-!
# The seven vertices exposed behind three consecutive sites
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexLayer
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation Region RimWord RingCut HexEar
variable {W : Type} {H : SimpleGraph W} {A B : Set W} {z y : Fin 6 → W} {v u : W}
  {ρ : Data H}

abbrev tip (i : Fin 7) := i.val < 4
def ix (i : Fin 7) := Fin.ofNat 6 (if tip i then i.val else i.val - 1)
def seven (z y : Fin 6 → W) (i : Fin 7) := if tip i then y (ix i) else z (ix i)

def Three (H : SimpleGraph W) (A : Set W) (z : Fin 6 → W) :=
  ∀ i : Fin 6, i.val < 3 → Thin H A (z i)

variable (s : Strip H A B z y)
include s

theorem Strip.inj : Function.Injective (seven z y) := by
  intro i j h
  have unique : ∀ i j : Fin 7, (tip i ↔ tip j) → ix i = ix j → i = j := by
    decide +kernel
  unfold seven at h
  split_ifs at h with a b b
  · exact unique _ _ (iff_of_true a b) (s.dist h)
  · exact (s.across _ _ h.symm).elim
  · exact (s.across _ _ h).elim
  exact unique _ _ (iff_of_false a b) (s.cut.dist h)

theorem Strip.rim (r : Ribbon H A z) (t : Three H A z)
    (i : Fin 7) : H.Adj (seven z y i) (seven z y (i + 1)) := by
  fin_cases i
  · exact s.join r (t 0 (by decide))
  · exact s.join r (t 1 (by decide))
  · exact s.join r (t 2 (by decide))
  · exact (s.left 3).symm
  · exact s.cut.rim 3
  · exact s.cut.rim 4
  exact s.right 5

theorem Strip.cross {i j : Fin 7} (a : tip i) (b : ¬ tip j)
    (h : H.Adj (z (ix j)) (y (ix i))) : j = i + 1 ∨ i = j + 1 := by
  exact (show ∀ i j : Fin 7, tip i → ¬ tip j →
    (ix j = ix i ∨ ix i = ix j + 1) → j = i + 1 ∨ i = j + 1 by decide +kernel)
    _ _ a b ((s.hits _ _).mp h)

variable [H.LocallyFinite] (geo : WheelGeometricDomain.Data ρ)
    (r : Ribbon H A z) (wide : Wide H A z 1)
include geo r wide

theorem Strip.chord (i j : Fin 7) (h : H.Adj (seven z y i) (seven z y j)) :
    j = i + 1 ∨ i = j + 1 := by
  have ne : i ≠ j := fun e => h.ne (congrArg _ e)
  unfold seven at h
  split_ifs at h with a b b
  · have cases : ∀ i j : Fin 7, tip i → tip j → i ≠ j →
        (j = i + 1 ∨ i = j + 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
        (i = 0 ∧ j = 3) ∨ (j = 0 ∧ i = 2) ∨ (j = 1 ∧ i = 3) ∨ (j = 0 ∧ i = 3) := by
      decide +kernel
    rcases cases _ _ a b ne with o|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact o
    · exact (s.shortcut geo 0 h).elim
    · exact (s.shortcut geo 1 h).elim
    · exact (s.longcut geo r wide h).elim
    · exact (s.shortcut geo 0 h.symm).elim
    · exact (s.shortcut geo 1 h.symm).elim
    exact (s.longcut geo r wide h.symm).elim
  · exact s.cross a b h.symm
  · exact (s.cross b a h).symm
  exact (show ∀ i j : Fin 7, ¬ tip i → ¬ tip j →
    (ix j = ix i + 1 ∨ ix i = ix j + 1) → j = i + 1 ∨ i = j + 1 by decide +kernel)
    _ _ a b (s.cut.chord _ _ h)

end
end FourColor.Augment.Local.Port.Dual.Moment.HexLayer
