import MettapediaFourColor.LocalPortFloodPivotGain

/-!
# A common colour on the chosen seams suffices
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


variable {n k : ℕ} [NeZero k] {L : Layout n k} {A : Set (Fin k)}

/-- Unmarked positions may also have the common colour. -/
def Accepts (L : Layout n k) (A : Set (Fin k)) :=
  ∀ w : Word k, Proper w → ∀ a, (∀ i ∈ A, w i = a) → Reaches L.Ready w

structure Tie (L : Layout n k) (A : Set (Fin k)) : Prop where
  gap : Layout.Spaced A
  early : First L (· ∈ A)
  order : ∃ h, Order (· ∈ A) h
  pins : ∀ i ∈ A, Twin L i
  sides : Flanks (· ∈ A)
  play : Accepts L A

theorem OptionAt.tie (f : OptionAt L A) : Tie L A := by
  refine ⟨f.test.gap,f.test.early,f.test.order,f.pins,f.sides,?_⟩
  intro w ok a pin
  apply f.strategy w ok a
  refine fun i => ⟨fun h => ?_,pin i⟩
  by_contra x
  obtain ⟨j,t,r⟩ := f.test.touch i x
  have eq := h.trans (pin j t).symm
  rcases r with rfl|rfl
  · exact (ok _) eq
  exact (ok _) eq.symm

/-- A reversal can fix a petal or pass between petals. The two
offsets allow a different axis on the rim and on the link. -/
def Axis (L : Layout n k) (t : Index n) (s : Fin k) :=
  ∀ i j, L.Joined i j → L.Joined (t - i) (s - j)

variable {t : Index n} {s : Fin k}

theorem Axis.play (sym : Axis L t s) (f : Accepts L A) :
    Accepts L {i | s - i ∈ A} := by
  intro w ok a pin V _ G z cuts p use agree
  have prop : Proper (fun i => w (s - i)) := by
    intro i
    change w (s - i) ≠ w (s - (i+1))
    have step := ok (s - (i+1))
    rw [show s - (i+1)+1 = s-i by abel] at step
    exact step.symm
  have named (i) (m : i ∈ A) : w (s - i) = a := pin _ (by
    change s - (s-i) ∈ A
    rwa [sub_sub_cancel])
  have d : Divides G (fun i => z (s - i)) := by
    simpa only [sub_eq_add_neg,add_comm s] using
      (PlanarCuts.reverse_divides (shift_divides cuts s))
  obtain ⟨q,m,b,x,h⟩ := f _ prop a named d p use
    (congrArg (fun l : Word k => fun i => l (s - i)) agree)
  refine ⟨q,m,b,fun i => x (t-i),fun i => ⟨(h _).1,?_,?_⟩⟩
  · have adj := (h (t-(i+1))).2.1
    rw [show t-(i+1)+1 = t-i by abel] at adj
    exact adj.symm
  intro u
  obtain ⟨v,e⟩ := sym i _ ⟨u,rfl⟩
  simpa only [Function.comp_apply,e,sub_sub_cancel] using (h (t-i)).2.2 v

theorem Near.reflect {a b : Fin k} (r : Near a b) (s : Fin k) :
    Near (s-a) (s-b) := by
  rcases r with rfl|rfl
  · right
    abel
  left
  abel

end Flood

end
end FourColor.Augment.Local.Port.Height
