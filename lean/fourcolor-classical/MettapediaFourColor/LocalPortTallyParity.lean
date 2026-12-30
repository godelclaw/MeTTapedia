import MettapediaFourColor.LocalPortTallyBudget

/-!
# How the degree parities encode the hidden components
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}

variable [Fintype W]


def shadow (G : SimpleGraph W) (x : W) (p : W → Ink) (a b c d : Ink) :=
  hidden G x p a b + hidden G x p a c + hidden G x p a d +
  hidden G x p b c + hidden G x p b d + hidden G x p c d

/-- The extra constant uses the original vertex count, including x. -/
def sign (G : SimpleGraph W) (x : W) (p : W → Ink) (a : Ink) :=
  (weight G x p a + Fintype.card W) % 2

structure Pattern (G : SimpleGraph W) (x : W) (p : W → Ink) (a b c d : Ink) : Prop where
  read : shadow G x p a b c d % 2 = sign G x p a
  gap : sign G x p b = sign G x p a
  left : sign G x p c + sign G x p a = 1
  right : sign G x p d + sign G x p a = 1

variable [G.LocallyFinite] {R : Data G}

/-- The two sites bounding the repeated occurrence have the same
colour, a. The site between them carries the other colour, b, with
that same sign. The last two colours have the opposite sign. -/
theorem parity (l : Law G R x z S) (hp : p ∈ S) (m : Readout p z a b c d) :
    Pattern G x p a b c d := by
  have n := totals m.toNames x p
  obtain ⟨i,j,k,f⟩ := weights m.toNames (l.closed.good p hp)
  obtain ⟨_,_,u,v,w,g,h,t⟩ := tight l hp m
  unfold Exact at u v w g h t
  constructor <;> simp only [sign,shadow] <;> omega

omit [G.LocallyFinite] in
/-- The sign at a particular name is unchanged if that name
does not participate in the switch. -/
theorem saved (l : c ≠ a) (r : c ≠ b) {C : Set W} :
    sign G x (trade p a b C) c = sign G x p c := by rw [sign,sign,preserves G l r]

end
end FourColor.Augment.Local.Port.Vertex.Tally
