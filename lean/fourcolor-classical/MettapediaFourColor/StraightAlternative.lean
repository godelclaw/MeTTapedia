import MettapediaFourColor.StraightControl

/-!
# A genuine quotient exchange or exact control after opening
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {H : SimpleGraph V} {p q : V → Ink} {d : Ink}

namespace Rigid

/-- Two quotient vertices change whether they agree in colour. -/
def Motion (H : SimpleGraph V) (p : V → Ink) :=
  ∃ q, Vertex.Step H p q ∧ Vertex.Proper H q ∧
    ∃ i j, ¬(q i = q j ↔ p i = p j)

theorem stationary (ok : Vertex.Proper H p) : ¬Motion H p ↔ Solid H p := by
  constructor
  · intro no c b dist i j u v
    by_contra unjoined
    let d := c+b
    have nz : d ≠ 0 := (ink_zero _ _).not.mpr dist
    have l : Vertex.flip H p d i i = p i + d := by simp [Vertex.flip]
    have r : Vertex.flip H p d i j = p j := by simp [Vertex.flip,d,unjoined]
    apply no
    refine ⟨_,⟨d,nz,i,rfl⟩,Vertex.flip_proper ok,i,j,?_⟩
    rw [l,r]
    exact (show ∀ x y a t : Ink, a ≠ t → (x=a ∨ x=t) → (y=a ∨ y=t) →
      ¬(x+(a+t)=y ↔ x=y) by decide +kernel) _ _ _ _ dist u v
  rintro h ⟨q,⟨a,nz,i,rfl⟩,_,x,y,ne⟩
  apply ne
  rw [swap h nz i]
  simp

end Rigid

namespace Strip

variable {s : Strip H 1} (t : s.Seat) {q : s.Label → Ink}

/-- A stationary failed start admits every specification at the
four tips subject only to the two rim conditions. -/
theorem alternatives [Fintype V] [DecidableEq V] [DecidableRel H.Adj] [H.LocallyFinite]
    {R : SimpleGraphDartRotation.Data H} (sphere : SphericalSixStarSupply.Sphere H R)
    (five : H.degree (s.c 0) = 5) (six : H.degree (s.c 1) = 6)
    (ok : Vertex.Proper s.quotient q) :
    s.FixedOutside q ∨ Rigid.Motion s.quotient q ∨ s.CompleteControl t (q ∘ s.label) := by
  by_cases move : Rigid.Motion s.quotient q
  · exact .inr (.inl move)
  exact (on_sphere t sphere five six ok ((Rigid.stationary ok).mp move)).imp_right Or.inr

end Strip

end
end FourColor.Augment.Local.Straight
