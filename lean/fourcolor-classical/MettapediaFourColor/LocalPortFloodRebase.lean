import MettapediaFourColor.LocalPortFloodAnchoredGain

/-!
# One order of the first edge suffices for a mirror pair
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


variable {n k : ℕ} [NeZero k] {L M : Layout n k} {A B : Set (Fin k)}

def FromZero (L : Layout n k) : Prop := ∃ A, OptionAt L A ∧ 0 ∈ A

theorem FromZero.both (u : FromZero L) (v : FromZero M) (f : Mirror L M)
    (b : Mirror M L) (span : ∀ i, L.Joined 0 i → i = 0 ∨ i = 1) : PinsFirst L := by
  obtain ⟨A,t,x⟩ := v
  intro i e
  rcases span i e with rfl|rfl
  · exact u
  exact ⟨flipSet A,t.mirror b f,show 1 - (1 : Fin k) ∈ A by rwa [sub_self]⟩

/-- Turn the petals and the outer rim by their respective offsets. -/
def Rebase (L M : Layout n k) (t : Index n) (s : Fin k) :=
  ∀ i j, L.Joined i j → M.Joined (i + t) (j + s)

variable {t : Index n} {s : Fin k}

theorem Rebase.ready (f : Rebase L M t s) {w : Word k}
    (r : M.Ready (fun i => w (i + -s))) : L.Ready w := by
  obtain ⟨a,x,h⟩ := r
  refine ⟨a,fun i => x (i+t),fun i => ⟨(h _).1,?_,?_⟩⟩
  · change x (i+t) ≠ x (i+1+t)
    rw [add_right_comm i 1 t]
    exact (h _).2.1
  intro z
  obtain ⟨u,e⟩ := f i _ ⟨z,rfl⟩
  simpa only [e,add_neg_cancel_right] using (h (i+t)).2.2 u

theorem Rebase.strategy (f : Rebase L M t s)
    (marks : ∀ i, i + -s ∈ B ↔ i ∈ A) (play : M.Strategy A) : L.Strategy B := by
  intro w ok a tie
  have prop : Proper (fun i => w (i + -s)) := by
    intro i
    change w (i + -s) ≠ w (i + 1 + -s)
    rw [add_right_comm i 1]
    exact ok _
  have anchor : Layout.Takes A (fun i => w (i + -s)) a :=
    fun i => (tie _).trans (marks i)
  intro V _ G z cuts p use agree
  obtain ⟨q,m,r⟩ := play _ prop _ anchor (shift_divides cuts (-s)) p use
    (congrArg (fun l : Word k => fun i => l (i + -s)) agree)
  exact ⟨q,m,f.ready (w := q ∘ z) r⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
