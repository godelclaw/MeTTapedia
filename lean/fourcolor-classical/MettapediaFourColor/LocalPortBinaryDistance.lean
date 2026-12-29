import MettapediaFourColor.LocalPortBinaryOverlap

/-!
# Actual Kempe classes as connectivity of binary labels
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

theorem Rounds.concat (t : Rounds H n p q) (e : Phase H q r a) :
    Rounds H (n + 1) p r := by
  induction n generalizing p with
  | zero =>
    have : p = q := t
    subst p
    exact ⟨a,r,e,rfl⟩
  | succ n ih =>
    obtain ⟨b,v,f,u⟩ := t
    exact ⟨b,v,f,ih u⟩

theorem collect (ok : Vertex.Proper H p) (e : Vertex.Route H p q) :
    ∃ n, Rounds H n p q := by
  induction e with
  | refl => exact ⟨0,rfl⟩
  | tail h s ih =>
    obtain ⟨a,d,i,rfl⟩ := s
    obtain ⟨n,t⟩ := ih
    refine ⟨n + 1,t.concat (a := a) ⟨d,Vertex.flip_proper (t.endpoints ok),?_⟩⟩
    intro x
    unfold flip
    split <;> simp

theorem route_iff [Finite W] (ok : Vertex.Proper H p) (finish : Vertex.Proper H q) :
    Vertex.Route H p q ↔ ∃ n, Span H n p q := by
  constructor
  · intro h
    obtain ⟨n,e⟩ := collect ok h
    exact ⟨n,((e.pad ok).pad ok).project ok⟩
  rintro ⟨n,a,b,na,nb,t⟩
  exact realize (n := n) ok finish ⟨a,b,na,nb,t.pad⟩

/-- At each end any specified nonzero projection can be used, for the
cost of at most one extra binary step at each end. -/
theorem extend_left (ok : Vertex.Proper H p) (na : a ≠ 0) (nb : b ≠ 0)
    (t : Chain H n (bit b ∘ p) Y) : Chain H (n + 1) (bit a ∘ p) Y := by
  by_cases d : a = b
  · subst b
    exact t.pad
  exact ⟨_,read ok na nb d,t⟩

theorem Chain.last (s : Chain H n X Y) (step : Fits H Y Z) :
    Chain H (n + 1) X Z := by
  induction n generalizing X with
  | zero => exact ⟨_,s,step⟩
  | succ n ih =>
    obtain ⟨y,e,f⟩ := s
    exact ⟨_,e,ih f⟩

theorem projections [Finite W] (ok : Vertex.Proper H p) (finish : Vertex.Proper H q)
    (na : a ≠ 0) (nb : b ≠ 0) :
    Vertex.Route H p q ↔ ∃ n, Chain H n (bit a ∘ p) (bit b ∘ q) := by
  rw [route_iff ok finish]
  constructor
  · rintro ⟨n,c,d,nc,nd,t⟩
    have u := extend_left ok na nc t
    by_cases h : d = b
    · subst d
      exact ⟨_,u⟩
    exact ⟨_,u.last (read finish nd nb h)⟩
  rintro ⟨n,t⟩
  exact ⟨n,a,b,na,nb,t⟩

end
end FourColor.Augment.Local.Port.Vertex.Binary
