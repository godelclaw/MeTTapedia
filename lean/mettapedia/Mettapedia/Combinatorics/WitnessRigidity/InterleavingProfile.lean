import Mathlib.Data.Set.Basic

/-!
# Guarantees about public terminal outcomes

The effectivity function lists all predicates a controller can force.
No finite alphabet or finite horizon is assumed.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
universe u v
variable {X : Type u} {Y : Type v}
structure Profile (X : Type u) where
  win : (X → Prop) → Prop
  mono : ∀ {p q}, (∀ x, p x → q x) → win p → win q
  all : win (fun _ => True)
  none : ¬win (fun _ => False)

instance : CoeFun (Profile X) (fun _ => (X → Prop) → Prop) := ⟨Profile.win⟩

namespace Profile
variable {a : Profile X} {p q : X → Prop}

theorem mem (h : a p) : ∃ x, p x := by
  by_contra hn
  exact a.none (a.mono (fun x hx => hn ⟨x,hx⟩) h)

def dual (a : Profile X) : Profile X where
  win p := ¬a (fun x => ¬p x)
  mono h hp hq := hp (a.mono (fun x hx hv => hx (h x hv)) hq)
  all h := a.none (a.mono (fun _ hn => hn trivial) h)
  none h := h (a.mono (fun _ _ he => he) a.all)

@[simp] theorem dual_apply : a.dual p ↔ ¬a (fun x => ¬p x) := Iff.rfl

@[ext] theorem ext {b : Profile X} (h : ∀ p, a p ↔ b p) : a = b := by
  cases a; cases b
  simp_all [funext_iff]

@[simp] theorem involutive : a.dual.dual = a := by
  ext p
  simp

theorem meet (hp : a p) (hq : a.dual q) : ∃ x, p x ∧ q x := by
  by_contra hn
  exact hq (a.mono (fun x hx hy => hn ⟨x,hx,hy⟩) hp)

theorem transversal : a p ↔ ∀ q, a.dual q → ∃ x, q x ∧ p x := by
  refine ⟨fun h q hq => ?_,fun h => ?_⟩
  · obtain ⟨x,hx,hy⟩ := meet h hq
    exact ⟨x,hy,hx⟩
  by_contra hn
  obtain ⟨x,hx,hy⟩ := h (fun x => ¬p x) (by simp [hn])
  exact hx hy

end Profile

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
