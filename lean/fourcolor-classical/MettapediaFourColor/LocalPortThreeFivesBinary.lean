import MettapediaFourColor.LocalPortThreeFivesNetwork

/-!
# Opposing implication paths for shared binary choices
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k : Fin 6}

open Vertex


namespace Binary

abbrev Literal (W : Type) := W × Bool
abbrev Ban (W : Type) := Literal W → Literal W → Prop

def rev (x : Literal W) : Literal W := (x.1, !x.2)

@[simp] theorem reverse_twice (x : Literal W) : rev (rev x) = x := by
  simp [rev]

def edge (B : Ban W) (x y : Literal W) := B x (rev y) ∨ B (rev y) x
abbrev Way (B : Ban W) := Relation.ReflTransGen (edge B)
def Clash (B : Ban W) := ∃ x, Way B x (rev x) ∧ Way B (rev x) x
def Reads (B : Ban W) (c : W → Bool) := ∀ u v, ¬ B (u,c u) (v,c v)

variable {B : Ban W} {x y : Literal W}

theorem back (h : Way B x y) : Way B (rev y) (rev x) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    exact .head (by unfold edge; rw [reverse_twice]; exact e.symm) ih

structure Closed (B : Ban W) (P : Literal W → Prop) : Prop where
  follows : ∀ ⦃x y⦄, P x → Way B x y → P y
  safe : ∀ ⦃x⦄, P x → ¬P (rev x)

variable {P : Literal W → Prop}

theorem Closed.extend (h : Closed B P) (free : ¬P (rev x)) (go : ¬ Way B x (rev x)) :
    Closed B (fun t => P t ∨ Way B x t) where
  follows _ _ m t := m.imp (fun a => h.follows a t) (fun a => a.trans t)
  safe y m n := by
    rcases m with m|m <;> rcases n with n|n
    · exact h.safe m n
    · exact free (h.follows m (by simpa using back n))
    · exact free (h.follows n (back m))
    · exact go (n.trans (back m))

theorem cover (no : ¬Clash B) (S : Finset W) :
    ∃ P, Closed B P ∧ ∀ u ∈ S, ∃ t, P (u,t) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => False,⟨fun _ _ h _ => h,fun _ h _ => h⟩,by simp⟩
  | @insert u s _ ih =>
    obtain ⟨P,h,all⟩ := ih
    by_cases done : ∃ t, P (u,t)
    · exact ⟨P,h,by simpa using And.intro done all⟩
    obtain ⟨t,go⟩ : ∃ t, ¬ Way B (u,t) (rev (u,t)) := by
      by_contra! bad
      exact no ⟨(u,false),bad false,bad true⟩
    refine ⟨_,h.extend (x := (u,t)) (fun e => done ⟨!t,e⟩) go,?_⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hs
    · exact ⟨t,Or.inr .refl⟩
    obtain ⟨d,r⟩ := all v hs
    exact ⟨d,Or.inl r⟩

theorem solve [Finite W] (no : ¬Clash B) : ∃ c, Reads B c := by
  let _ := Fintype.ofFinite W
  obtain ⟨P,h,all⟩ := cover no Finset.univ
  choose c sat using fun v => all v (Finset.mem_univ _)
  refine ⟨c,fun u v bad => h.safe (sat v) (h.follows (sat u) (.single ?_))⟩
  exact Or.inl (by rw [reverse_twice]; exact bad)

theorem forced {c : W → Bool} (h : Reads B c) (w : Way B x y)
    (start : c x.1 = x.2) : c y.1 = y.2 := by
  induction w with
  | refl => exact start
  | @tail x y _ e ih =>
    by_contra diff
    have r : c y.1 = !y.2 := by revert diff; cases c y.1 <;> cases y.2 <;> decide
    rcases e with e|e
    · apply h x.1 y.1
      rw [ih,r]
      exact e
    apply h y.1 x.1
    rw [ih,r]
    exact e

theorem satisfiable [Finite W] : (∃ c, Reads B c) ↔ ¬ Clash B := by
  refine ⟨?_,solve⟩
  rintro ⟨c,h⟩ ⟨⟨v,t⟩,w,u⟩
  by_cases e : c v = t
  · have a : c v = !t := forced h w e
    rw [e] at a
    cases t <;> contradiction
  have a : c v = !t := by revert e; cases c v <;> cases t <;> decide
  exact e (forced h u a)

end Binary

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
