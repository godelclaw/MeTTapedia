import MettapediaFourColor.LocalPortFloodShell

/-!
# Finite perimeter conditions for any petal profile
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {n k : ℕ} [NeZero k] {L : Layout n k}
  [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = n + 5)
  (s : ∀ i : Index n, H.degree (petal R d (-i)) = L.width i + 4)
  (ord : L.Ordered)


def Twin (L : Layout n k) (v : Fin k) :=
  ∃ i j, i ≠ j ∧ L.Joined i v ∧ L.Joined j v

def First (L : Layout n k) (T : Fin k → Prop) :=
  ∀ i, ¬T i → Twin L i ∨
    (∃ j, Near i j ∧ ¬T j ∧ Twin L j) ∨
    (∃ a b, a ≠ b ∧ T a ∧ T b ∧ Near i a ∧ Near i b)

def Quick (L : Layout n k) (a b : Fin k) :=
    (∃ i, L.Joined i a ∧ L.Joined i b) ∨
    (¬Arc a b ∧ ∃ i j, L.Joined i a ∧ (-j = -i + 1 ∨ -i = -j + 1) ∧ L.Joined j b)

def Paths (L : Layout n k) (T : Fin k → Prop) :=
  ∀ a, T a → ∀ b, T b → a ≠ b → Quick L a b

theorem joined {i : Index n} {v : Fin k} (h : L.Joined i v) :
    H.Adj (petal R d (-i)) (L.z geo d deg s ord v) := by
  obtain ⟨t,rfl⟩ := h
  rw [L.read geo d deg s ord _ _ (by have := t.isLt; omega)]
  have e := (WheelNeighborhood.around R
    (EvenWheelBoundaryReading.base R d geo.cyclic deg geo.triangular (-i))
    (L.width i + 3 - t.val)).adj
  rw [WheelNeighborhood.around_fst] at e
  exact e

theorem twin {v : Fin k} (p : Twin L v) :
    Double H (Wheel.core H d.fst) (L.z geo d deg s ord v) := by
  obtain ⟨i,j,u,a,b⟩ := p
  refine ⟨_,.inr (petal_adjacent R d (-i)),_,.inr (petal_adjacent R d (-j)),?_,
    joined geo d deg s ord a,joined geo d deg s ord b⟩
  exact fun e => u (neg_injective (petal_injective R d geo.cyclic deg e.symm))

theorem launch {T : Fin k → Prop} (p : First L T) :
    Release H (Wheel.core H d.fst) (L.z geo d deg s ord) T := by
  intro i e
  rcases p i e with u|⟨j,h,n,w⟩|t
  · exact .inl (twin geo d deg s ord u)
  · exact .inr (.inl ⟨j,h,n,twin geo d deg s ord w⟩)
  exact .inr (.inr t)

theorem close_of_quick {i j : Fin k} (p : Quick L i j) :
    Close H (Wheel.core H d.fst) (L.z geo d deg s ord) i j := by
  rcases p with ⟨c,m,l⟩|⟨u,c,t,m,f,l⟩
  · exact .inl ⟨_,.inr (petal_adjacent R d (-c)),joined geo d deg s ord m,joined geo d deg s ord l⟩
  exact .inr ⟨u,_,.inr (petal_adjacent R d (-c)),_,.inr (petal_adjacent R d (-t)),
    joined geo d deg s ord m,(petal_edge_iff R d geo.cyclic deg geo.triangular
      geo.triangle_facial _ _).mpr f,joined geo d deg s ord l⟩

theorem paths {T : Fin k → Prop} (p : Paths L T) :
    Short H (Wheel.core H d.fst) (L.z geo d deg s ord) T :=
  fun i a j b ne _ => close_of_quick geo d deg s ord (p i a j b ne)

end Flood

end
end FourColor.Augment.Local.Port.Height
