import MettapediaFourColor.LocalPortExchangeRank
import MettapediaFourColor.LocalPortMomentMass

/-!
# An inductive invariant for single-visit exchange plans
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open Dual.Moment
namespace Closure

variable {W : Type} {G : SimpleGraph W} {p q r t : W → Ink} {i j k v : W} {a : Ink}
  {F : SimpleGraph W} {s : List W} {b : List (List W)} {links : List (W × W)}

/-- Record only the intermediate fields. The difference from the original
field tells which vertices have already been visited. -/
def Fresh (p r t : W → Ink) := ∀ i, r i ≠ p i → t i = r i

def Invariant (G : SimpleGraph W) (p : W → Ink) (I : (W → Ink) → Prop) :=
  ∀ ⦃r t⦄, I r → Step G r t → Fresh p r t → I t

theorem stays {I : (W → Ink) → Prop} (safe : Invariant G p I)
    (start : I p) (steps : Plan G p q (fun _ => True)) : I q := by
  have across : ∀ s, ReflTransGen (Direct G q (fun _ => True)) p s →
      I s ∧ ∀ i, s i ≠ p i → s i = q i := by
    intro s w
    induction w with
    | refl => exact ⟨start,fun i h => (h rfl).elim⟩
    | @tail r t _ edge ih =>
      have land : ∀ i, t i ≠ r i → t i = q i := fun i => edge.2 i trivial
      refine ⟨safe ih.1 edge.1 ?_,?_⟩
      · intro i ne
        by_contra changed
        exact changed ((land i changed).trans (ih.2 i ne).symm)
      intro i ne
      by_cases same : t i = r i
      · rw [same] at ne ⊢
        exact ih.2 i ne
      exact land i same
  exact (across _ steps).1

/-- It is enough to close just the components on the retained graph.
A removed vertex can be left unchanged throughout. -/
def Tracks (r : W → Ink) (m : W) (I : (W → Ink) → Prop) :=
  ∃ t, I t ∧ ∀ i, i ≠ m → r i = t i

theorem ignore_site {m : W} {I : (W → Ink) → Prop}
    (safe : ∀ ⦃r a i⦄, I r → a ≠ 0 → i ≠ m →
      Fresh p r (flip (erase G (· = m)) r a i) → I (flip (erase G (· = m)) r a i)) :
    Invariant (erase G (· = m)) p (fun r => Tracks r m I) := by
  rintro r _ ⟨t,mem,match'⟩ ⟨a,nz,i,rfl⟩ fresh
  have out : ∀ {s : W → Ink} {i j}, (chains (erase G (· = m)) s a).Reachable i j →
      (i = m ↔ j = m) := by
    intro s i j e
    rw [reachable_iff_reflTransGen] at e
    induction e with
    | refl => rfl
    | tail _ e ih => exact ih.trans ⟨fun h => (e.1.1 h).elim,fun h => (e.1.2.1 h).elim⟩
  have equal : chains (erase G (· = m)) r a = chains (erase G (· = m)) t a := by
    ext x y
    change (_ ∧ r x + r y = a) ↔ (_ ∧ t x + t y = a)
    exact ⟨fun h => ⟨h.1,by rw [← match' _ h.1.1,← match' _ h.1.2.1,h.2]⟩,
      fun h => ⟨h.1,by rw [match' _ h.1.1,match' _ h.1.2.1,h.2]⟩⟩
  by_cases z : i = m
  · refine ⟨t,mem,fun j ne => ?_⟩
    exact (ite_eq_right (fun h => ne ((out h).mp z))).trans (match' _ ne)
  have both (j) (ne : j ≠ m) :
      flip (erase G (· = m)) r a i j = flip (erase G (· = m)) t a i j := by
    unfold flip
    simp only [equal,match' j ne]
  refine ⟨_,safe mem nz z ?_,both⟩
  intro j seen
  by_cases k : j = m
  · exact ite_eq_right (fun h => z ((out h).mpr k))
  rw [← match' _ k] at seen
  rw [← both _ k,← match' _ k]
  exact fresh j seen

end Closure

end
end FourColor.Augment.Local.Port.Vertex.Exchange
