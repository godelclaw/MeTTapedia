import MettapediaFourColor.LocalPortWeave
import MettapediaFourColor.LocalPortJoint

/-!
# Requesting an oriented return

Only an oppositely directed turn can close a cut in a planar
exterior. A response may switch either or both colour pairs
on either shore. Keep the end colouring for the next request.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k] {w : Word k} {P : Word k → Prop}

def DiskReaches (P : Word k → Prop) (w : Word k) :=
  ∀ {W : Type} [Finite W] {H : SimpleGraph W} {z : Fin k → W},
    PlanarCuts H z → ∀ p, Vertex.Proper H p → p ∘ z = w →
      ∃ q, Vertex.Route H p q ∧ P (q ∘ z)

theorem Reaches.via (r : Reaches P w) : DiskReaches P w :=
  fun disk => r disk.divides

theorem directed {choices : List (Word k)} {a : Ink} {i : Fin k}
    (nz : a ≠ 0) (first : Turn w a i)
    (plan : ∀ j, Turn w a j → bit a (w i) ≠ bit a (w j) → Give w a i j i j choices)
    (next : ∀ t ∈ choices, DiskReaches P t) : DiskReaches P w := by
  intro W _ H z disk p ok eq
  subst w
  obtain ⟨j,ne,y,m⟩ := disk.divides p a i first
  obtain ⟨v,mem,f⟩ := List.any_eq_true.mp (plan j y (disk.direction ⟨ne.symm,m⟩))
  obtain ⟨q,path,e⟩ := realize ok nz m m (of_decide_eq_true f)
  obtain ⟨q',tail,out⟩ := next v mem disk q (Vertex.route_proper ok path) e
  exact ⟨q',path.trans tail,out⟩

end FourColor.Augment.Local.Port.Dual
