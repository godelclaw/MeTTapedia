import MettapediaFourColor.LocalPortFloodTwoLargeGain

/-!
# Two anchor choices with no common uncovered edge
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


variable {k : ℕ} [NeZero k] [H.LocallyFinite] {z : Fin k → W} {A B : Set (Fin k)}

/-- In a cycle of length at least four, any site touching both
ends of an edge must be one of them if equality is allowed. -/
def EdgeOnly (k : ℕ) [NeZero k] :=
  ∀ i j x : Fin k, Near i j → Near i x → Near j x → False

def CrossMarks (A B : Set (Fin k)) :=
  ∀ i j, i ∉ A → j ∉ A → Near i j → i ∈ B ∨ j ∈ B

theorem HotClique.alternate (c : HotClique H z) (edge : EdgeOnly k)
    (a : Layout.Spaced A) (b : Layout.Spaced B) (sep : CrossMarks A B) :
    ¬BlockedEnds H z (· ∈ A) ∨ ¬BlockedEnds H z (· ∈ B) := by
  by_contra! h
  obtain ⟨i,j,xi,yj,e,_,ai,aj⟩ := h.1.gap a c
  obtain ⟨u,v,xu,yv,f,_,bu,bv⟩ := h.2.gap b c
  have off (x) (m : x ∈ B) (t : Hot H z x) : False :=
    edge u v x f (c u x bu t (fun w => xu (w.symm ▸ m)))
      (c v x bv t (fun w => yv (w.symm ▸ m)))
  exact (sep i j xi yj e).elim (fun k => off i k ai) (fun k => off j k aj)

def TwoPlays {n : ℕ} (L : Layout n k) :=
  EdgeOnly k ∧ ∃ A B, OptionAt L A ∧ OptionAt L B ∧ CrossMarks A B

end Flood

end
end FourColor.Augment.Local.Port.Height
