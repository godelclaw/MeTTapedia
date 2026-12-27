import MettapediaFourColor.LocalPortFloodOutsideWheel

/-!
# Testing whether there is a second large face by a short walk
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable [H.LocallyFinite] {a v : W}

theorem not_except_iff {n} : ¬ExceptBall H v n a ↔
    ∃ b, b ≠ v ∧ 7 ≤ H.degree b ∧ ∃ w : H.Walk a b, w.length ≤ n := by
  induction n generalizing a with
  | zero =>
    rw [ExceptBall]
    constructor
    · intro fail
      exact ⟨a,fun e => fail (fun _ => e),Classical.byContradiction
        (fun m => fail (fun h => (m h).elim)),.nil,le_rfl⟩
    rintro ⟨b,e,h,w,m⟩ t
    cases w with
    | nil => exact e (t h)
    | cons _ l => simp at m
  | succ n ih =>
    rw [ExceptBall]
    constructor
    · intro f
      by_cases good : 7 ≤ H.degree a → a = v
      · by_contra miss
        apply f
        refine ⟨good,?_⟩
        intro i e
        by_contra off
        obtain ⟨b,d,h,w,m⟩ := ih.mp off
        exact miss ⟨b,d,h,.cons e w,by simpa using m⟩
      exact ⟨a,fun e => good (fun _ => e),Classical.byContradiction
        (fun m => good (fun h => (m h).elim)),.nil,Nat.zero_le _⟩
    rintro ⟨b,e,h,w,m⟩ ⟨here,t⟩
    cases w with
    | nil => exact e (here h)
    | cons l w => exact ih.mpr ⟨_,e,h,w,by simpa using m⟩ (t _ l)

end Flood

end
end FourColor.Augment.Local.Port.Height
