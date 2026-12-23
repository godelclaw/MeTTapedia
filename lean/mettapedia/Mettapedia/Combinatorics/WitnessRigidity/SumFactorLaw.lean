import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Exactly which distinctions survive all additive contexts?

Let A and B be disjoint sets of positive and negative observations.
An additive context contributes a value from C. We require that A + C
and B + C remain disjoint. Two positive values can still be told apart
in every such context precisely when their difference occurs, up to
sign, between a positive and a negative. Two context values suffice
to witness failure. No finiteness or linearity assumptions are needed.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SumFactor
open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] {A B C : Set G} {a b : G}

def protectedPair (A B : Set G) (a b : G) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, x - y = a - b ∨ x - y = b - a

def covered (A B : Set G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → protectedPair A B a b

def reads {R : Type*} (A B : Set G) (r : G → R) : Prop :=
  ∀ C : Set G, Disjoint (A + C) (B + C) →
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ C, ∀ d ∈ C, a + c = b + d → r a = r b

theorem protectedPair.prevents (h : protectedPair A B a b)
    (s : Disjoint (A + C) (B + C)) {c d : G} (hc : c ∈ C) (hd : d ∈ C)
    (e : a + c = b + d) : False := by
  obtain ⟨x,hx,y,hy,f|f⟩ := h
  · have g : x + c = y + d := by
      rw [add_comm y, ← sub_eq_sub_iff_add_eq_add, f, sub_eq_sub_iff_add_eq_add, e, add_comm b]
    exact Set.disjoint_left.mp s (Set.mem_add.mpr ⟨x,hx,c,hc,g⟩)
      (Set.mem_add.mpr ⟨y,hy,d,hd,rfl⟩)
  · have g : x + d = y + c := by
      rw [add_comm y, ← sub_eq_sub_iff_add_eq_add, f, sub_eq_sub_iff_add_eq_add, ← e, add_comm a]
    exact Set.disjoint_left.mp s (Set.mem_add.mpr ⟨x,hx,d,hd,g⟩)
      (Set.mem_add.mpr ⟨y,hy,c,hc,rfl⟩)

theorem two_values (s : Disjoint A B) :
    Disjoint (A + {a,b}) (B + {a,b}) ↔ ¬ protectedPair A B a b := by
  refine ⟨fun h p => p.prevents h (c := b) (d := a) (by simp) (by simp) (add_comm _ _), ?_⟩
  intro p
  apply Set.disjoint_left.mpr
  intro z hz gz
  obtain ⟨x,hx,c,hc,rfl⟩ := Set.mem_add.mp hz
  obtain ⟨y,hy,d,hd,e⟩ := Set.mem_add.mp gz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc hd
  rcases hc with rfl|rfl <;> rcases hd with rfl|rfl
  · exact Set.disjoint_left.mp s hx ((add_right_cancel e) ▸ hy)
  · exact p ⟨x,hx,y,hy,.inr (sub_eq_sub_iff_add_eq_add.mpr (by rw [← e,add_comm y]))⟩
  · exact p ⟨x,hx,y,hy,.inl (sub_eq_sub_iff_add_eq_add.mpr (by rw [← e,add_comm y]))⟩
  · exact Set.disjoint_left.mp s hx ((add_right_cancel e) ▸ hy)

theorem reads_iff {R : Type*} {r : G → R} (s : Disjoint A B) :
    reads A B r ↔ ∀ a ∈ A, ∀ b ∈ A, r a ≠ r b → protectedPair A B a b := by
  constructor
  · intro h a ha b hb ne
    by_contra n
    exact ne (h _ ((two_values s).mpr n) a ha b hb b (by simp) a (by simp) (add_comm a b))
  · intro h C q a ha b hb c hc d hd e
    by_contra n
    exact (h a ha b hb n).prevents q hc hd e

theorem covered_iff (s : Disjoint A B) : covered A B ↔ reads A B id :=
  (reads_iff s).symm

end Mettapedia.Combinatorics.WitnessRigidity.SumFactor
