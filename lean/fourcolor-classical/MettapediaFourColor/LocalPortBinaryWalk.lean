import MettapediaFourColor.LocalPortBinaryPair

/-!
# Unlabelled binary steps between fixed named colourings
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

/-- A path with n intermediate binary words. -/
def Chain (H : SimpleGraph W) : ℕ → (W → F2) → (W → F2) → Prop
  | 0, x, y => Fits H x y
  | n+1, x, y => ∃ z, Fits H x z ∧ Chain H n z y

theorem Chain.pad (path : Chain H n X Y) : Chain H (n+1) X Y := by
  cases n with
  | zero =>
    have e : Fits H X Y := path
    exact ⟨_,e.third.1,e.third.2⟩
  | succ n =>
    obtain ⟨z,e,t⟩ := path
    exact ⟨_,e.third.1,_,e.third.2,t⟩

def Span (H : SimpleGraph W) (n : ℕ) (p q : W → Ink) :=
  ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ Chain H n (bit a ∘ p) (bit b ∘ q)

/-- Repeated directions do not cost another binary constraint. The
third bit of any compatible pair can always subdivide a step. -/
theorem Span.prepend (step : Phase H p r a) (s : Span H n r q) :
    Span H (n+1) p q := by
  obtain ⟨b,c,nb,nc,t⟩ := s
  refine ⟨a,c,step.1,nc,?_⟩
  rw [show bit a ∘ p = bit a ∘ r from funext (Trail.steady step)]
  by_cases d : a = b
  · subst b
    exact Chain.pad t
  exact ⟨_,read step.2.1 step.1 nb d,t⟩

def Rounds (H : SimpleGraph W) : ℕ → (W → Ink) → (W → Ink) → Prop
  | 0, p, q => p = q
  | n+1, p, q => ∃ a r, Phase H p r a ∧ Rounds H n r q

theorem Rounds.route [Finite W] (ok : Vertex.Proper H p) (r : Rounds H n p q) :
    Vertex.Route H p q := by
  induction n generalizing p with
  | zero =>
    have : p = q := r
    rw [this]
    exact .refl
  | succ n ih =>
    obtain ⟨a,t,e,f⟩ := r
    exact (e.route ok).trans (ih e.2.1 f)

theorem Rounds.endpoints (ok : Vertex.Proper H p) (r : Rounds H n p q) :
    Vertex.Proper H q := by
  induction n generalizing p with
  | zero =>
    have : p = q := r
    rwa [← this]
  | succ n ih =>
    obtain ⟨a,t,e,f⟩ := r
    exact ih e.2.1 f

theorem Rounds.pad (ok : Vertex.Proper H p) (r : Rounds H n p q) :
    Rounds H (n+1) p q :=
  ⟨ink 1,p,⟨by decide +kernel,ok,fun _ => .inl rfl⟩,r⟩

end
end FourColor.Augment.Local.Port.Vertex.Binary
