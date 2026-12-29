import MettapediaFourColor.LocalPortCubeLift

/-!
# A phase selects a union of actual two-colour components
-/
namespace FourColor.Augment.Local.Port.Vertex.Cube
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}

variable {r : W → Ink} {a : Ink}

/-- A phase shifts any subset of vertices in one direction, as long as
the new colouring is proper. This forces the subset to be a union of
whole components of the current two-colour graph. -/
def Phase (H : SimpleGraph W) (p q : W → Ink) (a : Ink) :=
  a ≠ 0 ∧ Vertex.Proper H q ∧ ∀ i, p i = q i ∨ p i + a = q i

theorem Phase.names (phase : Phase H p q a) (i j) :
    name p i j = name q i j ∨ name p i j + a = name q i j :=
  (show ∀ x y v w a : Ink, (x = v ∨ x+a = v) → (y = w ∨ y+a = w) →
    x+y = v+w ∨ x+y+a = v+w by decide +kernel) _ _ _ _ _ (phase.2.2 i) (phase.2.2 j)

theorem Phase.edges (phase : Phase H p q a) (ok : Vertex.Proper H p)
    {i j} (ij : H.Adj i j) : name p i j = a ↔ name q i j = a :=
  (show ∀ x y a : Ink, x ≠ 0 → y ≠ 0 → (x = y ∨ x+a = y) → (x = a ↔ y = a) by
    decide +kernel) _ _ _ (regular.mpr (ok ij)) (regular.mpr (phase.2.1 ij)) (phase.names i j)

theorem Phase.constant (phase : Phase H p q a) (ok : Vertex.Proper H p)
    {i j} (path : (chains H p a).Reachable i j) : diff p q i = diff p q j := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => rfl
  | tail _ e ih =>
    exact ih.trans (diff_eq.mpr (e.2.trans ((phase.edges ok e.1).mp e.2).symm))

theorem Phase.route [Finite W] (phase : Phase H p q a) (ok : Vertex.Proper H p) :
    Vertex.Route H p q :=
  Vertex.translate ok phase.1 phase.2.2 fun _ _ adj => phase.edges ok adj

/-- An edge originally named a is never split by a phase of direction a.
It may change during phases of other directions. -/
def Respects (H : SimpleGraph W) (p q r : W → Ink) (a : Ink) :=
  ∀ ⦃i j⦄, H.Adj i j → name p i j = a → name q i j = name r i j

def Safe (H : SimpleGraph W) (p q r : W → Ink) :=
  ∃ a : Ink, Phase H q r a ∧ Respects H p q r a

theorem Phase.safe (phase : Phase H p q a) (ok : Vertex.Proper H p) : Safe H p p q :=
  ⟨a,phase,fun _ _ ij e => e.trans ((phase.edges ok ij).mp e).symm⟩

theorem Safe.route [Finite W] (ok : Vertex.Proper H q) (h : Safe H p q r) : Vertex.Route H q r :=
  h.choose_spec.1.route ok

end
end FourColor.Augment.Local.Port.Vertex.Cube
