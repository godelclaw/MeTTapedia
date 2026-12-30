import MettapediaFourColor.LocalPortWeaveReach
import MettapediaFourColor.LocalPortExchangeOrder

/-!
# Choosing both the final colouring and its exchange schedule
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Weave
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor Push
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Vertex.Exchange

variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {A : W → Ink → Prop}
  {i j k : W} {S T : Finset W} {n : ℕ}

/-- Only cycles downstream of a mandatory switch can obstruct
a schedule in which every vertex changes at most once. -/
def Turnable (H : SimpleGraph W) (p q : W → Ink) (A : W → Ink → Prop) :=
  ∀ ⦃i j⦄, Take H p q A i → Arrow H p q i j → From H p q j i → q j = p i

theorem Take.arrow (h : Take H p q A i) (e : Arrow H p q i j) :
    Take H p q A j := h.next e.1 e.2

theorem Take.follow (h : Take H p q A i) (path : From H p q i j) :
    Take H p q A j := by
  induction path with
  | refl => exact h
  | tail _ e ih => exact ih.arrow e

theorem Take.component (h : Take H p q A i) (path : From H p q i j)
    (ok : Vertex.Proper H r) (allow : ∀ i, A i (r i)) (m : Mix p q r) :
    ReflTransGen (Arc H p r) i j := by
  induction path with
  | refl => exact .refl
  | tail e a ih =>
    exact ih.tail ⟨trivial,trivial,a.1,((h.follow e).mandatory ok allow m).trans a.2⟩

theorem least_edge (a : Vertex.Proper H p)
    (h : Arc H p (least H p q A) i j) :
    Take H p q A i ∧ Arrow H p q i j := by
  have t := h.2.2.2
  unfold least at t
  split at t
  · next e => exact ⟨e,h.2.2.1,t⟩
  exact (a h.2.2.1 t).elim

theorem Turnable.plan [Finite W] (h : Turnable H p q A)
    (a : Vertex.Proper H p) (b : Vertex.Proper H q) :
    Plan H p (least H p q A) (fun _ => True) := by
  apply (plan_iff (least_proper a b)).mpr
  intro i j e r
  obtain ⟨must,w⟩ := least_edge a e
  have path : From H p q j i := by
    clear e must w
    induction r with
    | refl => exact .refl
    | tail _ s ih => exact ih.tail (least_edge a s).2
  exact (ite_eq_left (must.arrow w)).trans (h must w path)

theorem direct_iff [Finite W] (a : Vertex.Proper H p) (b : Vertex.Proper H q) :
    (∃ r, Mix p q r ∧ (∀ i, A i (r i)) ∧ Plan H p r (fun _ => True)) ↔
      (∀ S, ¬Blocked H p q A S) ∧ Turnable H p q A := by
  constructor
  · rintro ⟨r,m,allow,plan⟩
    have ok := Vertex.route_proper a plan.route
    constructor
    · intro S block
      obtain ⟨i,_,x,y⟩ := block.witness ok allow
      exact (m i).elim x y
    intro i j t e path
    have k : Arc H p r i j :=
      ⟨trivial,trivial,e.1,(t.mandatory ok allow m).trans e.2⟩
    have next := t.arrow e
    have cycle := next.component path ok allow m
    exact (next.mandatory ok allow m).symm.trans (plan.necessary ok k cycle)
  rintro ⟨no,turn⟩
  exact ⟨_,least_mix,least_ok no,turn.plan a b⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Weave
