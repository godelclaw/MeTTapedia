import MettapediaFourColor.ShoreChange

/-!
# Keeping one switch per actual component

The vertices of the constraint graph are connected components
before gluing. The geometry can visit one component many times.
Each visit must get the same answer.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Shores
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {K : Set W} {p q r : W → Ink} {a b c d : Ink}
open Wheel.Parallel.Ternary.ThreeFives.Binary
abbrev Answers {T : Type} := @Wheel.Parallel.Ternary.ThreeFives.Binary.Reads T
variable {σ : Ink ≃ Ink} {i j : W} {s t : Bool}
def links (H : SimpleGraph W) (K : Set W) (p q : W → Ink) (a b : Ink) :
    SimpleGraph W where
  Adj i j := H.Adj i j ∧
    ((i ∈ K ∧ j ∈ K ∧ q i + q j = a) ∨ (i ∉ K ∧ j ∉ K ∧ p i + p j = b))
  symm := by
    constructor
    intro i j h
    rcases h with ⟨e,⟨u,v,z⟩|⟨u,v,z⟩⟩
    · exact ⟨e.symm,.inl ⟨v,u,(add_comm _ _).trans z⟩⟩
    exact ⟨e.symm,.inr ⟨v,u,(add_comm _ _).trans z⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

abbrev Nodes (H : SimpleGraph W) (K : Set W) (p q : W → Ink) (a b : Ink) :=
  (links H K p q a b).ConnectedComponent

abbrev node (H : SimpleGraph W) (K : Set W) (p q : W → Ink) (a b : Ink) :=
  (links H K p q a b).connectedComponentMk

def forbid (H : SimpleGraph W) (K : Set W) (p q : W → Ink) (a b : Ink)
    (σ : Ink ≃ Ink) : Ban (Nodes H K p q a b) := fun x y =>
  ∃ i j, i ∈ K ∧ j ∉ K ∧ H.Adj i j ∧
    node H K p q a b i = x.1 ∧ node H K p q a b j = y.1 ∧
    σ (choice (q i) a x.2) = choice (p j) b y.2

theorem share {x y d : Ink} (h : x + y = d)
    (ne : choice x d s ≠ choice y d t) : s = t :=
  (show ∀ x y d : Ink, ∀ u v, x + y = d → choice x d u ≠ choice y d v → u = v
    by decide +kernel) _ _ _ _ _ h ne

theorem keep {x y d : Ink} (ne : x ≠ y) (h : x + y = d → s = t) :
    choice x d s ≠ choice y d t :=
  (show ∀ x y d : Ink, ∀ u v, x ≠ y → (x+y = d → u = v) → choice x d u ≠ choice y d v
    by decide +kernel) _ _ _ _ _ ne h

theorem constant {f : W → Bool}
    (ok : Vertex.Proper H (fun x => offer K p q a b σ x (f x)))
    (path : (links H K p q a b).Reachable i j) : f i = f j := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => rfl
  | tail _ e ih =>
    apply ih.trans
    have ne := ok e.1
    rcases e.2 with ⟨u,v,h⟩|⟨u,v,h⟩
    · simp only [offer,u,v,ite_true] at ne
      exact share h (fun same => ne (by rw [same]))
    simp only [offer,u,v,ite_false] at ne
    exact share h ne

theorem projected {f : W → Bool}
    (ok : Vertex.Proper H (fun x => offer K p q a b σ x (f x))) :
    ∃ c, Answers (forbid H K p q a b σ) c := by
  let c : Nodes H K p q a b → Bool := fun u => f u.out
  have fix (x : W) : c (node H K p q a b x) = f x :=
    constant ok (ConnectedComponent.exact (node H K p q a b x).out_eq)
  refine ⟨c,?_⟩
  rintro X Y ⟨u,v,l,r,e,h,k,t⟩
  change node H K p q a b u = X at h
  change node H K p q a b v = Y at k
  subst X Y
  simp only [fix] at t
  exact ok e (by simpa only [offer,l,r,ite_true,ite_false] using t)

theorem lifted (l : ColourOn H K q) (r : ColourOn H Kᶜ p)
    {c} (h : Answers (forbid H K p q a b σ) c) :
    Vertex.Proper H (fun i => offer K p q a b σ i (c (node H K p q a b i))) := by
  intro i j e
  simp only [offer]
  split_ifs with u v v
  · exact σ.injective.ne (keep (l u v e) (fun s => congrArg c
      (ConnectedComponent.sound (Adj.reachable
        (show (links H K p q a b).Adj i j from ⟨e,.inl ⟨u,v,s⟩⟩)))))
  · exact fun eq => h _ _ ⟨i,j,u,v,e,rfl,rfl,eq⟩
  · exact fun eq => h _ _ ⟨j,i,v,u,e.symm,rfl,rfl,eq.symm⟩
  exact keep (r u v e) (fun s => congrArg c
    (ConnectedComponent.sound (Adj.reachable
      (show (links H K p q a b).Adj i j from ⟨e,.inr ⟨u,v,s⟩⟩))))

theorem components [Finite W] (l : ColourOn H K q) (r : ColourOn H Kᶜ p)
    (u : a ≠ 0) (v : b ≠ 0) :
    Both H K p q a b σ ↔ ¬ Opposed (forbid H K p q a b σ) := by
  rw [exact_round l r u v, ← lists,← satisfiable]
  constructor
  · rintro ⟨z,h,t⟩
    choose f m using t
    have s : Vertex.Proper H (fun i => offer K p q a b σ i (f i)) := by
      rwa [show (fun i => offer K p q a b σ i (f i)) = z from funext m]
    exact projected s
  rintro ⟨c,h⟩
  exact ⟨_,lifted l r h,fun i => ⟨_,rfl⟩⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Shores
