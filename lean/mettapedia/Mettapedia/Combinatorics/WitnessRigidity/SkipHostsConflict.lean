import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsSparse

/-!
# A bounded neighborhood for the conflicts of each oriented edge
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad SkipProgram
open scoped Classical

variable {V A : Type*}

noncomputable section


variable [Fintype A] {G : A → A → Prop} {k : ℕ} {p q : A × A} {i j : A}

def Conflict (G : A → A → Prop) (p q : A × A) :=
  ∃ i j, Incident p i ∧ Incident q j ∧ (i = j ∨ G i j)

def closed (G : A → A → Prop) (p : A × A) :=
  insert p.1 (insert p.2 (nb G p.1 ∪ nb G p.2))

theorem Conflict.flip (hg : Sparse G k) (h : Conflict G p q) : Conflict G q p := by
  obtain ⟨i,j,hi,hj,he⟩ := h
  exact ⟨j,i,hj,hi,he.imp Eq.symm (hg.sym i j)⟩

theorem mem_closed (hi : Incident p i) (hj : i = j ∨ G i j) : j ∈ closed G p := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|h <;> simp [closed, *]

theorem near (h : Conflict G p q) (hq : q ∈ arcs G) : q ∈ touches G (closed G p) := by
  obtain ⟨i,j,hi,hj,he⟩ := h
  have hc := mem_closed hi he
  refine mem_filter.mpr ⟨hq,?_⟩
  rcases hj with rfl|rfl
  · exact Or.inl hc
  · exact Or.inr hc

theorem neighborhood (hg : Sparse G k) (p : A × A) :
    (touches G (closed G p)).card ≤ 40400 := by
  refine (touch_bound hg _).trans (Nat.mul_le_mul_left 200 ?_ : _ ≤ 200 * 202)
  have h₁ := hg.degree p.1
  have h₂ := hg.degree p.2
  have h₃ := card_union_le (nb G p.1) (nb G p.2)
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by omega)) 1)

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
