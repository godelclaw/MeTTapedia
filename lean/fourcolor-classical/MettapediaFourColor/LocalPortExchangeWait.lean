import MettapediaFourColor.LocalVertexKempe

/-!
# Which cycles force a second change?
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {p q t : W → Ink} {i j r : W} {a : Ink}
  {K : W → Prop}

/-- i wants the colour currently held by its neighbour j. Restrict
to vertices on which at most one change is allowed. -/
def Wait (G : SimpleGraph W) (p q : W → Ink) (K : W → Prop) (i j : W) :=
  K i ∧ K j ∧ G.Adj i j ∧ q i = p j

def Reversible (G : SimpleGraph W) (p q : W → Ink) (K : W → Prop) :=
  ∀ ⦃i j⦄, Wait G p q K i j → ReflTransGen (Wait G p q K) j i → q j = p i

/-- On the protected vertices, a change must go directly to the target.
Every change elsewhere is still a whole Kempe exchange. -/
def Direct (G : SimpleGraph W) (q : W → Ink) (K : W → Prop) (p t : W → Ink) :=
  Step G p t ∧ ∀ i, K i → t i ≠ p i → t i = q i

abbrev Plan (G : SimpleGraph W) (p q : W → Ink) (K : W → Prop) :=
  ReflTransGen (Direct G q K) p q

theorem routeTo (π : ReflTransGen (Direct G q K) p t) : Route G p t := by
  induction π with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail e.1

theorem Plan.route (π : Plan G p q K) : Route G p q := routeTo π

theorem switch_iff (nz : a ≠ 0) :
    flip G p a r i ≠ p i ↔ (chains G p a).Reachable r i := by
  unfold flip
  split
  next y =>
    exact iff_of_true (fun eq => nz (add_left_cancel (eq.trans (add_zero _).symm))) y
  next n => exact iff_of_false (fun h => h rfl) n

/-- A waiting vertex which moves now must swap with its blocker in
this very component. -/
theorem Direct.follow (s : Direct G q K p t) (w : Wait G p q K i j)
    (changed : t i ≠ p i) : t j ≠ p j ∧ q j = p i := by
  obtain ⟨⟨a,nz,r,rfl⟩,done⟩ := s
  have reach := (switch_iff nz).mp changed
  have diff : p i + a = p j := by
    have eq := (done i w.1 changed).trans w.2.2.2
    rwa [flip,ite_eq_left reach] at eq
  have arc : (chains G p a).Adj i j := by
    refine ⟨w.2.2.1,?_⟩
    rw [← diff,←add_assoc,(ink_zero _ _).mpr rfl,zero_add]
  have jump := reach.trans arc.reachable
  have ch := (switch_iff nz).mpr jump
  refine ⟨ch,(done j w.2.1 ch).symm.trans ?_⟩
  rw [flip,ite_eq_left jump,← diff,add_assoc,(ink_zero _ _).mpr rfl,add_zero]

theorem Direct.closed (s : Direct G q K p t)
    (path : ReflTransGen (Wait G p q K) i j) (changed : t i ≠ p i) : t j ≠ p j := by
  induction path with
  | refl => exact changed
  | tail _ e ih => exact (s.follow e ih).1

theorem Direct.rest (s : Direct G q K p t)
    (path : ReflTransGen (Wait G p q K) i j) (off : t j = p j) :
    ReflTransGen (Wait G t q K) i j := by
  induction path with
  | refl => exact .refl
  | @tail k j _ e ih =>
    have prev : t k = p k := by_contra fun n => (s.follow e n).1 off
    exact (ih prev).tail ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.trans off.symm⟩

theorem Direct.before (s : Direct G q K p t) (ok : Reversible G t q K) :
    Reversible G p q K := by
  intro i j w path
  by_cases e : t i = p i
  · have f : t j = p j := by_contra fun n => s.closed path n e
    exact (ok ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.trans f.symm⟩ (s.rest path e)).trans e
  exact (s.follow w e).2

/-- Any closed walk with a one-way request must touch a vertex on
which some step changes to a colour other than its final one. -/
theorem Plan.necessary (π : Plan G p q K) (target : Proper G q) :
    Reversible G p q K := by
  induction π using ReflTransGen.head_induction_on with
  | refl => exact fun _ _ h _ => False.elim (target h.2.2.1 h.2.2.2)
  | head e _ ih => exact e.before ih

end
end FourColor.Augment.Local.Port.Vertex.Exchange
