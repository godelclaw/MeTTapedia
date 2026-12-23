import Mettapedia.Combinatorics.WitnessRigidity.InterleavingProfile

/-!
# Well-founded games with an independent controller and environment
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
universe u v
variable {X : Type u} {Y : Type v}
variable {p q : X → Prop}
inductive Tree (X : Type u) : Type (u+1)
  | done (x : X)
  | choose {I : Type u} (h : Nonempty I) (f : I → Tree X)
  | reveal {I : Type u} (h : Nonempty I) (f : I → Tree X)

namespace Tree

def guarantees : Tree X → (X → Prop) → Prop
  | .done x, p => p x
  | .choose _ f, p => ∃ a, guarantees (f a) p
  | .reveal _ f, p => ∀ a, guarantees (f a) p

theorem weaken (g : Tree X) (h : ∀ x, p x → q x) (hg : g.guarantees p) :
    g.guarantees q := by
  induction g with
  | done x => exact h x hg
  | choose _ f ih => obtain ⟨i,hi⟩ := hg; exact ⟨i,ih i hi⟩
  | reveal _ f ih => exact fun i => ih i (hg i)

theorem true_win (g : Tree X) : g.guarantees (fun _ => True) := by
  induction g with
  | done => exact trivial
  | choose h _ ih => obtain ⟨i⟩ := h; exact ⟨i,ih i⟩
  | reveal _ _ ih => exact ih

theorem false_loss (g : Tree X) : ¬g.guarantees (fun _ => False) := by
  induction g with
  | done => exact id
  | choose _ _ ih => rintro ⟨i,hi⟩; exact ih i hi
  | reveal h _ ih => obtain ⟨i⟩ := h; exact fun h => ih i (h i)

def summary (g : Tree X) : Profile X :=
  ⟨g.guarantees,fun h => g.weaken h,g.true_win,g.false_loss⟩

@[simp] theorem run (g : Tree X) (p : X → Prop) : g.summary p ↔ g.guarantees p := Iff.rfl

end Tree

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
