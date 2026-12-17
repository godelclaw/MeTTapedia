import Mettapedia.Combinatorics.WitnessRigidity.BlockGuard

/-!
# Every selection of the required outcomes generates the outside cube

At the optimum, even closing the representatives just by
three-corner completion gives every assignment. This works
for any choice of required constants, provided every live
outcome is required.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

open Diagram

variable {T U : BlockTree} {D E : Diagram} {a b : Bool}
variable {q : Bool → Prop} {R : D.Out → Prop} {S : E.Out → Prop}
variable {P : (node a D E).Out → Prop} {x : D.Out} {y : E.Out}
variable {X : Type*} {p : X → D.Out}

theorem Least.rigid (t : Induces D T) (h : Least D T q) : Rigid D q := by
  induction t generalizing q with
  | inner s =>
    refine ⟨⟨(),(),rfl,fun _ _ => rfl⟩,?_⟩
    intro R _ r x
    obtain ⟨y,m,_⟩ := r.live ()
    exact m
  | branch a t u l r =>
    obtain ⟨x,y⟩ := h.split t u
    exact (l x).join (r y) t.formula h.serves
  | left a t u z ih =>
    obtain ⟨v,n,b,m⟩ := h.left t u z
    obtain ⟨_,_,k⟩ := toggle_exists u z n a
    exact (ih v).guard_right t.formula k b m
  | right a t z u ih =>
    obtain ⟨v,n,b,m⟩ := h.right u t z
    obtain ⟨_,_,k⟩ := toggle_exists t z n a
    exact (ih v).guard_left t k b m

theorem Serves.full (h : Serves D (fun _ => True)) : D.Full := by
  rintro (b|i)
  · exact h.forced _ trivial
  exact h.active i

theorem Least.of_optimal (eq : D.n = T.size + T.extra) (f : D.Full) :
    Least D T (fun _ => True) :=
  ⟨⟨f.active,fun i _ => f.forced i⟩,fun {_} u s => eq.le.trans (u.lower s.full)⟩

theorem Induces.completion (t : Induces D T) (eq : D.n = T.size + T.extra)
    (h : Complete D R) (all : ∀ r, Seen D R r) : ∀ x, R x := by
  have f : D.Full := by
    intro r
    obtain ⟨x,_,e⟩ := all r
    exact ⟨x,e⟩
  apply (Least.rigid t (Least.of_optimal eq f)).spans h
  exact ⟨fun _ => all _,fun _ _ => all _⟩

theorem Induces.lift (t : Induces D T) (eq : D.n = T.size + T.extra)
    (all : Function.Surjective (D.cut ∘ p)) (h : Complete D R)
    (ok : ∀ x, R (p x)) : ∀ x, R x := by
  apply t.completion eq h
  intro r
  obtain ⟨x,e⟩ := all r
  exact ⟨p x,ok x,e⟩

/-- Fixed outside bits and repeated variables of either polarity give
proper subsets closed under completion. The same test applies to all
other proper subsets with this property. -/
theorem Induces.strict (t : Induces D T) (all : Function.Surjective (D.cut ∘ p))
    (h : Complete D R) (ok : ∀ x, R (p x)) (miss : ∃ w, ¬ R w) :
    T.size + T.extra < D.n := by
  have f : D.Full := fun r => by
    obtain ⟨x,e⟩ := all r
    exact ⟨p x,e⟩
  apply (t.lower f).lt_of_ne
  intro e
  obtain ⟨w,b⟩ := miss
  exact b (t.lift e.symm all h ok w)

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
