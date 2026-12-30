import MettapediaFourColor.LocalPortWeaveGuards
import MettapediaFourColor.LocalPortWeaveCover
import MettapediaFourColor.LocalPortChamberTypes

/-!
# Exact search along conflict paths with overlapping leaves
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Weave
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor Push
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {A : W → Ink → Prop}
  {i j k : W} {S T : Finset W} {n : ℕ}
variable {z : Fin 6 → W} {x y : Ink}

/-- A leaf uses the joint boundary relation on all its pieces. A step
spends one exception on a current path and updates every adjacent list. -/
inductive Recipe (p q : W → Ink) : SimpleGraph W → (W → Ink → Prop) → ℕ → Prop where
  | leaf {H : SimpleGraph W} {A : W → Ink → Prop} {n : ℕ}
      {I : Type} {D : I → W → Prop} {B : W → Prop} {t : W → Ink} :
      Cover H D B → Fits H p q A D B t → Recipe p q H A n
  | step {H : SimpleGraph W} {A : W → Ink → Prop} {n : ℕ}
      {S : Finset W} {i : W} {c : Ink} : Blocked H p q A S → i ∈ S → Outside p q i c → A i c →
      Recipe p q (drop H i) (guard H A i c) n → Recipe p q H A (n+1)

theorem Recipe.within (a : Vertex.Proper H p) (b : Vertex.Proper H q)
    (h : Recipe p q H A n) : Within H p q A n := by
  induction h with
  | leaf c fits =>
    obtain ⟨r,u,v,B,size,m⟩ := (c.exact a b).mpr ⟨_,fits⟩
    exact ⟨r,u,v,B,size.trans (Nat.zero_le _),m⟩
  | step _ _ _ l _ ih => exact include_site l (ih (drop_ok a) (drop_ok b))

theorem Recipe.of_within {I : Type} {D : I → W → Prop} {B : W → Prop}
    (c : Cover H D B) (a : Vertex.Proper H p) (b : Vertex.Proper H q)
    (w : Within H p q A n) : Recipe p q H A n := by
  induction n generalizing H A with
  | zero =>
    obtain ⟨_,h⟩ := (c.exact a b).mp w
    exact .leaf c h
  | succ n ih =>
    by_cases stops : ∀ S, ¬Blocked H p q A S
    · obtain ⟨_,h⟩ := (c.exact a b).mp ((zero_iff a b).mpr stops)
      exact .leaf c h
    obtain ⟨_,h⟩ := not_forall.mp stops
    have block := not_not.mp h
    obtain ⟨i,m,v,e,s,win⟩ := (branch block).mp w
    have d : Cover (drop H i) D B := ⟨c.sites,fun _ _ k => c.edges k.2.2,c.shared⟩
    exact .step block m e s (ih d (drop_ok a) (drop_ok b) win)

/-- Two distinct centre colours impose ordinary, simultaneous lists
on the six rim sites. The shared sites must avoid both. -/
def arcs (z : Fin 6 → W) (x y : Ink) (i : W) (c : Ink) :=
  ((i = z 0 ∨ i = z 1 ∨ i = z 2 ∨ i = z 3) → x ≠ c) ∧
  ((i = z 3 ∨ i = z 4 ∨ i = z 5 ∨ i = z 0) → y ≠ c)

theorem arcs_fill (ne : x ≠ y) (l : ∀ i, arcs z x y i (r i)) : Chamber.Fill (r ∘ z) :=
  ⟨x,y,ne,(l _).1 (.inl rfl),(l _).1 (.inr (.inl rfl)),
   (l _).1 (.inr (.inr (.inl rfl))),(l _).1 (.inr (.inr (.inr rfl))),
   (l _).2 (.inl rfl),(l _).2 (.inr (.inl rfl)),
   (l _).2 (.inr (.inr (.inl rfl))),(l _).2 (.inr (.inr (.inr rfl)))⟩

def Shut (H : SimpleGraph W) (p q : W → Ink) (A : W → Ink → Prop) :=
  ∃ S, Blocked H p q A S ∧ ∀ i ∈ S, ∀ c, Outside p q i c → A i c → Stops H p q A i c

theorem shut_iff (a : Vertex.Proper H p) (b : Vertex.Proper H q) :
    Shut H p q A ↔ ¬ Within H p q A 1 := by
  constructor
  · rintro ⟨_,h,r⟩ w
    obtain ⟨i,u,c,v,z,ok⟩ := (one_iff a b h).mp w
    exact ok (r i u c v z)
  intro no
  by_cases blocked : ∃ S, Blocked H p q A S
  · obtain ⟨S,h⟩ := blocked
    exact ⟨S,h,fun i m c diff legal => by_contra fun t =>
      no ((one_iff a b h).mpr ⟨i,m,c,diff,legal,t⟩)⟩
  obtain ⟨r,h,u,B,size,mem⟩ := (zero_iff a b).mpr (not_exists.mp blocked)
  exact (no ⟨r,h,u,B,by omega,mem⟩).elim

end
end FourColor.Augment.Local.Port.Dual.Moment.Weave
