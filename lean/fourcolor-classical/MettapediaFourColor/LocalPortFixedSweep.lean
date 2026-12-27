import MettapediaFourColor.LocalPortFixedClose

/-!
# A schedule of individual gap requests
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Fixed

def axisAt (i : ℕ) := axes.get ⟨i % 3, Nat.mod_lt i (by decide : 0 < 3)⟩

theorem axis_mem (i : ℕ) : axisAt i ∈ axes := List.get_mem _ _

def request (k : ℕ) [NeZero k] (m j : ℕ) := m ||| ask (axisAt (j / (k+1))) m
  (⟨j % (k+1),Nat.mod_lt j (by omega)⟩ : Fin (k+1))

def sweep (k m : ℕ) [NeZero k] (l : List ℕ) := l.foldl (request k) m

variable {P : Word (k + 1) → Prop} {m : ℕ}

theorem sweep_sound (l : List ℕ) (prior : Sound P m) : Sound P (sweep k m l) := by
  induction l generalizing m with
  | nil => exact prior
  | cons j l ih =>
    rw [sweep,List.foldl_cons]
    apply ih
    intro w hw h
    rw [request,seen_or] at h
    rcases h with yes|yes
    · exact prior w hw yes
    exact ask_sound prior w hw (axis_mem _) yes

theorem sweep_route (prior : Sound P m) (l : List ℕ)
    (test : legal k &&& away k (sweep k m l) = 0) :
    ∀ w, Proper w → Reaches P w :=
  route (sweep_sound l prior) 0 test

end Fixed

end
end FourColor.Augment.Local.Port.Wheel.Parallel
