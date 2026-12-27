import MettapediaFourColor.LocalPortFloodFarTouching

/-!
# A failed repair puts a large face within a bounded number of steps of every pentagon
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype


variable [H.LocallyFinite] {a b : W}

/-- The bound includes the starting vertex. -/
theorem not_small_iff {n} : ¬SmallBall H n a ↔
    ∃ b, 7 ≤ H.degree b ∧ ∃ w : H.Walk a b, w.length ≤ n := by
  induction n generalizing a with
  | zero =>
    rw [SmallBall]
    constructor
    · exact fun f => ⟨a,Nat.lt_of_not_ge f,.nil,le_rfl⟩
    rintro ⟨b,h,w,m⟩ t
    cases w with
    | nil => exact Nat.not_lt_of_ge t h
    | cons _ l => simp at m
  | succ n ih =>
    rw [SmallBall]
    constructor
    · intro f
      by_cases hi : 7 ≤ H.degree a
      · exact ⟨a,hi,.nil,Nat.zero_le _⟩
      by_contra miss
      apply f
      refine ⟨by omega,?_⟩
      intro i e
      by_contra off
      obtain ⟨b,h,w,m⟩ := ih.mp off
      exact miss ⟨b,h,.cons e w,by simpa using m⟩
    rintro ⟨b,h,w,m⟩ ⟨low,t⟩
    cases w with
    | nil => exact Nat.not_lt_of_ge low h
    | cons e l => exact ih.mpr ⟨_,h,l,by simpa using m⟩ (t _ e)

end Flood

end
end FourColor.Augment.Local.Port.Height
