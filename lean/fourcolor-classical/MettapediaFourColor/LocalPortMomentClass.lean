import MettapediaFourColor.LocalPortMomentMass
import MettapediaFourColor.LocalPortRestrict

/-!
# Counts restricted to a Kempe class

A predicate stable under all exchanges on a punctured graph is
also stable when a subset of the deleted edges is restored. An
exchange there may split into several components on restriction.
This lets the three centre counts use the same exterior class.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G H : SimpleGraph W} {p : W → Ink} {u v : W}

variable {P : (W → Ink) → Prop}

def Stable (H : SimpleGraph W) (P : (W → Ink) → Prop) :=
  ∀ ⦃p q⦄, Vertex.Proper H p → Vertex.Route H p q → (P q ↔ P p)

theorem Stable.all (H : SimpleGraph W) : Stable H (fun _ => True) :=
  fun _ _ _ _ => Iff.rfl

theorem reverse {q : W → Ink} (ok : Vertex.Proper H p) (e : Vertex.Route H p q) :
    Vertex.Route H q p := by
  induction e with
  | refl => exact .refl
  | @tail x y h s ih =>
    obtain ⟨a,n,r,rfl⟩ := s
    have eq := chains_eq (a := a) (Vertex.route_proper ok h) r
    refine Relation.ReflTransGen.head (b := x) ⟨a,n,r,?_⟩ ih
    funext j
    simp only [Vertex.flip,eq]
    split <;> simp [add_assoc]

theorem Stable.orbit (H : SimpleGraph W) (t : W → Ink) : Stable H (Vertex.Route H t) :=
  fun _ _ ok e => ⟨fun h => h.trans (reverse ok e),fun h => h.trans e⟩

theorem Stable.larger [Finite W] (s : Stable H P) (sub : H ≤ G) : Stable G P := by
  intro p q ok r
  exact s (fun _ _ h => ok (sub h)) (Vertex.restrict id (fun _ _ h => sub h) ok r)

theorem isolated [DecidableEq W] {I : W → Prop} (hu : I u) (p : W → Ink) (a : Ink) :
    Vertex.Route (erase G I) p (Function.update p u a) := by
  by_cases eq : a = p u
  · rw [eq,Function.update_eq_self]
    exact .refl
  let c := p u + a
  have n : c ≠ 0 := fun h => eq ((ink_zero _ _).mp h).symm
  refine Relation.ReflTransGen.single ⟨c,n,u,?_⟩
  funext i
  by_cases e : i = u
  · subst i
    rw [Function.update_self,Vertex.flip,ite_eq_left Reachable.rfl]
    exact (show ∀ x y : Ink, y = x + (x+y) by decide +kernel) _ _
  rw [Function.update_of_ne e,Vertex.flip,ite_eq_right]
  intro walk
  rw [reachable_iff_reflTransGen] at walk
  induction walk with
  | refl => exact e rfl
  | tail _ l ih => exact ih (fun h => l.1.1 (h.symm ▸ hu))

theorem Stable.edit [DecidableEq W] {I : W → Prop} (s : Stable (erase G I) P)
    (ok : Vertex.Proper (erase G I) p) (hu : I u) (a : Ink) :
    P (Function.update p u a) ↔ P p :=
  s ok (isolated hu p a)

variable [Fintype W] [DecidableEq W]

def slice (H : SimpleGraph W) (P : (W → Ink) → Prop) : Finset (W → Ink) :=
  Finset.univ.filter fun p => Vertex.Proper H p ∧ P p

theorem Stable.closed (s : Stable H P) : Closed H (slice H P) where
  good := fun _ h => (Finset.mem_filter.mp h).2.1
  step := by
    intro p hp q st
    obtain ⟨ok,a⟩ := (Finset.mem_filter.mp hp).2
    have r : Vertex.Route H p q := .single st
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Vertex.route_proper ok r,(s ok r).mpr a⟩

def count (P : (W → Ink) → Prop) (G : SimpleGraph W) (u v : W) : ℤ :=
  ∑ p : W → Ink, if Defect G u v p ∧ P p then (1:ℤ) else 0

theorem count_all (G : SimpleGraph W) (u v : W) :
    count (fun _ => True) G u v = mass G u v := by
  simp only [count,mass,and_true]

theorem counted : 0 < count P G u v ↔ ∃ p, Defect G u v p ∧ P p := by
  constructor
  · intro h
    by_contra e
    have n : count P G u v = 0 := Finset.sum_eq_zero fun p _ =>
      ite_eq_right (fun k => e ⟨p,k⟩)
    omega
  rintro ⟨p,k⟩
  apply Finset.sum_pos'
  · intro q _
    split <;> decide
  exact ⟨p,Finset.mem_univ _,by rw [ite_eq_left k]; decide⟩

theorem nonneg : 0 ≤ count P G u v :=
  Finset.sum_nonneg fun _ _ => by split <;> decide

theorem symmetric (P : (W → Ink) → Prop) (G : SimpleGraph W) (u v : W) :
    count P G u v = count P G v u := by
  refine Finset.sum_congr rfl fun p _ => ?_
  have eq : Defect G u v p ↔ Defect G v u p :=
    ⟨fun h => ⟨h.1.symm,fun _ _ e t => (h.2 e t).symm⟩,
     fun h => ⟨h.1.symm,fun _ _ e t => (h.2 e t).symm⟩⟩
  simp only [eq]

end
end FourColor.Augment.Local.Port.Dual.Moment
