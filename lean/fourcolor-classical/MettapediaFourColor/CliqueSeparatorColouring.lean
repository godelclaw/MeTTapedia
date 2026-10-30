import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-!
# Whole-colouring reconstruction along clique separators

A separator consists of actual induced shores with no edge between their
exclusive interiors. Both complete colourings are retained. One permutation
of the entire right-hand palette aligns their shared clique; independent
choices at individual interface vertices are never used.
-/

namespace FourColor.CliqueSeparatorColouring

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

abbrev ColouringOn (s : Finset V) (C : Type*) := (G.induce (s : Set V)).Coloring C

/-- A proper separation of the induced graph on `s`. The two shores
overlap precisely in the shared clique. -/
structure Split (s left right : Finset V) : Prop where
  left_subset : left ⊆ s
  right_subset : right ⊆ s
  cover : left ∪ right = s
  left_strict : left.card < s.card
  right_strict : right.card < s.card
  clique : G.IsClique ((left ∩ right : Finset V) : Set V)
  small : (left ∩ right).card ≤ 3
  edges : ∀ ⦃u v⦄, u ∈ left → u ∉ right → v ∈ right → v ∉ left → ¬ G.Adj u v

def restrict {s t : Finset V} {C : Type*} (subset : s ⊆ t)
    (colour : ColouringOn G t C) : ColouringOn G s C :=
  SimpleGraph.Coloring.mk (fun v => colour ⟨v.val,subset v.2⟩)
    (fun adjacent => colour.valid adjacent)

theorem align {left right : Finset V} {C : Type*}
    (clique : G.IsClique ((left ∩ right : Finset V) : Set V))
    (a : ColouringOn G left C) (b : ColouringOn G right C) :
    ∃ p : Equiv.Perm C, ∀ v (hl : v ∈ left) (hr : v ∈ right),
      p (b ⟨v,hr⟩) = a ⟨v,hl⟩ := by
  let leftColour (v : ↥(left ∩ right)) := a ⟨v.val,(Finset.mem_inter.mp v.2).1⟩
  let rightColour (v : ↥(left ∩ right)) := b ⟨v.val,(Finset.mem_inter.mp v.2).2⟩
  have li : Function.Injective leftColour := by
    intro v w same
    by_contra different
    exact a.valid (v := ⟨v.val,(Finset.mem_inter.mp v.2).1⟩)
      (w := ⟨w.val,(Finset.mem_inter.mp w.2).1⟩)
      (clique v.2 w.2 (fun eq => different (Subtype.ext eq))) same
  have ri : Function.Injective rightColour := by
    intro v w same
    by_contra different
    exact b.valid (v := ⟨v.val,(Finset.mem_inter.mp v.2).2⟩)
      (w := ⟨w.val,(Finset.mem_inter.mp w.2).2⟩)
      (clique v.2 w.2 (fun eq => different (Subtype.ext eq))) same
  obtain ⟨p,agrees⟩ := Equiv.Perm.exists_extending_pair rightColour leftColour ri li
  exact ⟨p,fun v hl hr => agrees ⟨v,Finset.mem_inter.mpr ⟨hl,hr⟩⟩⟩

/-- Every pair of complete shore colourings reconstructs, after one global
palette permutation on the right. The complete left witness is unchanged. -/
theorem reconstruct {s left right : Finset V} {C : Type*}
    (split : Split G s left right)
    (a : ColouringOn G left C) (b : ColouringOn G right C) :
    ∃ p : Equiv.Perm C, ∃ c : ColouringOn G s C,
      (∀ v (hl : v ∈ left), c ⟨v,split.left_subset hl⟩ = a ⟨v,hl⟩) ∧
      (∀ v (hr : v ∈ right), c ⟨v,split.right_subset hr⟩ = p (b ⟨v,hr⟩)) := by
  obtain ⟨p,agrees⟩ := align G split.clique a b
  have covered (v : ↥s) : v.val ∈ left ∨ v.val ∈ right := by
    rw [← Finset.mem_union,split.cover]
    exact v.2
  let field (v : ↥s) : C :=
    if hl : v.val ∈ left then a ⟨v.val,hl⟩ else p (b ⟨v.val,(covered v).resolve_left hl⟩)
  have onLeft (v : ↥s) (hl : v.val ∈ left) : field v = a ⟨v.val,hl⟩ := by
    simp [field,hl]
  have onRight (v : ↥s) (hr : v.val ∈ right) : field v = p (b ⟨v.val,hr⟩) := by
    by_cases hl : v.val ∈ left
    · rw [onLeft v hl]
      exact (agrees v.val hl hr).symm
    · simp [field,hl]
  have valid {u v : ↥s} (adjacent : (G.induce (s : Set V)).Adj u v) :
      field u ≠ field v := by
    by_cases ul : u.val ∈ left
    · by_cases vl : v.val ∈ left
      · rw [onLeft u ul,onLeft v vl]
        exact a.valid adjacent
      · have vr := (covered v).resolve_left vl
        have ur : u.val ∈ right := by
          by_contra outside
          exact split.edges ul outside vr vl adjacent
        rw [onRight u ur,onRight v vr]
        exact fun eq => b.valid (v := ⟨u.val,ur⟩) (w := ⟨v.val,vr⟩)
          adjacent (p.injective eq)
    · have ur := (covered u).resolve_left ul
      have vr : v.val ∈ right := by
        by_contra outside
        have vl := (covered v).resolve_right outside
        exact split.edges vl outside ur ul adjacent.symm
      rw [onRight u ur,onRight v vr]
      exact fun eq => b.valid (v := ⟨u.val,ur⟩) (w := ⟨v.val,vr⟩)
        adjacent (p.injective eq)
  exact ⟨p,SimpleGraph.Coloring.mk field valid,
    fun v hl => onLeft ⟨v,split.left_subset hl⟩ hl,
    fun v hr => onRight ⟨v,split.right_subset hr⟩ hr⟩

theorem colorable {s left right : Finset V} {n : ℕ}
    (split : Split G s left right)
    (a : (G.induce (left : Set V)).Colorable n)
    (b : (G.induce (right : Set V)).Colorable n) :
    (G.induce (s : Set V)).Colorable n := by
  obtain ⟨_,c,_,_⟩ := reconstruct G split a.some b.some
  exact ⟨c⟩

end
end FourColor.CliqueSeparatorColouring
