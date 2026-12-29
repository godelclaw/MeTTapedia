import MettapediaFourColor.LocalPortExchangeOffer

/-!
# A directed path decides exchanges using two destinations
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Star
variable {W A : Type} {G : SimpleGraph W} {p q s : W → A}
  {o a b c : A} {x y i j u v : W} {K : W → Prop}

/-- All bad edges have the same endpoints. We allow a missing
edge, in which case we also ask for a separation at its ends. -/
structure Fault (G : SimpleGraph W) (p : W → A) (o : A) (x y : W) : Prop where
  start : p x = o
  finish : p y = o
  only : ∀ ⦃i j⦄, G.Adj i j → p i = p j → (i = x ∧ j = y) ∨ (i = y ∧ j = x)

theorem Fault.ground (d : Fault G p o x y) : Ground G p o := by
  intro i j e h
  rcases d.only e h with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact d.start
  exact d.finish

theorem Fault.split (d : Fault G p o x y) (n : s x ≠ s y)
    (e : G.Adj i j) (l : p i = o) (r : p j = o) : s i ≠ s j := by
  rcases d.only e (l.trans r.symm) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact n
  exact Ne.symm n

/-- Only neighbours of old colour o have a choice. -/
def Two (p : W → A) (o a b : A) (s : W → A) :=
  ∀ i, p i = o → s i = a ∨ s i = b

theorem Offer.forced (r : Offer G p o s) (h : Arc G p o a b i j)
    (first : s i = a) : s j ≠ b :=
  fun last => r.clear i j (by rw [first,last]; exact h)

theorem Offer.follow (r : Offer G p o s) (t : Two p o a b s)
    (e : ReflTransGen (Arc G p o a b) i j) (hi : s i = a) : s j = a := by
  induction e with
  | refl => exact hi
  | tail _ h ih => exact (t _ h.2.1).resolve_right (r.forced h ih)

/-- Repeating the directed colour pattern o,a,b,o passes
the choice a forward. This is the only obstruction with two choices. -/
theorem binary (d : Fault G p o x y) (la : a ≠ o) (lb : b ≠ o) (diff : a ≠ b) :
    (∃ s, Offer G p o s ∧ Two p o a b s ∧ s x = a ∧ s y = b) ↔
      ¬ReflTransGen (Arc G p o a b) x y := by
  constructor
  · rintro ⟨_,r,t,l,k⟩ h
    exact diff ((r.follow t h l).symm.trans k)
  intro miss
  let R := ReflTransGen (Arc G p o a b) x
  let s := fun i => if R i then a else b
  have act {i : W} (h : R i) : s i = a := ite_eq_left h
  have stay {i : W} (h : ¬R i) : s i = b := ite_eq_right h
  have src : s x = a := act .refl
  have dst : s y = b := stay miss
  have two : Two p o a b s := by
    intro i _
    by_cases h : R i
    · exact .inl (act h)
    exact .inr (stay h)
  have nz : ∀ i, p i = o → s i ≠ o := by
    intro i h
    rcases two i h with t|t
    · rwa [t]
    rwa [t]
  have away : s x ≠ s y := by rwa [src,dst]
  refine ⟨s,⟨nz,fun _ _ => d.split away,?_⟩,two,src,dst⟩
  intro i j e
  have ne := e.diff d.ground (nz i e.1)
  by_cases u : R i <;> by_cases v : R j
  · exact ne ((act u).trans (act v).symm)
  · rw [act u,stay v] at e
    exact v (u.tail e)
  · rw [stay u,act v] at e
    exact u (v.tail e.turn)
  exact ne ((stay u).trans (stay v).symm)

theorem binary_exact (d : Fault G p o x y) (la : a ≠ o) (lb : b ≠ o) (diff : a ≠ b) :
    (∃ q, Realizes G p o q q ∧ Two p o a b q ∧ q x = a ∧ q y = b) ↔
      ¬ReflTransGen (Arc G p o a b) x y := by
  rw [← binary d la lb diff]
  constructor
  · rintro ⟨q,r,t,l,k⟩
    refine ⟨q,r.offer ?_,t,l,k⟩
    intro i h
    rcases t i h with e|e
    · rwa [e]
    rwa [e]
  rintro ⟨s,r,t,l,k⟩
  let u := r.realize d.ground
  refine ⟨_,⟨u.proper,fun _ _ => rfl,u.spare⟩,fun i h => ?_,
    (u.source _ d.start).trans l,(u.source _ d.finish).trans k⟩
  rw [u.source _ h]; exact t i h

end Star

end
end FourColor.Augment.Local.Port.Vertex.Exchange
