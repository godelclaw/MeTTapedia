import MettapediaFourColor.LocalPortWeaveReach

/-!
# A third choice on a forced path gives a strictly smaller problem
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Weave
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor Push
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {A : W → Ink → Prop}
  {i j k : W} {S T : Finset W} {n : ℕ}
variable {c : Ink}

/-- Keep the vertex type. The chosen site is isolated in the smaller graph. -/
abbrev drop (H : SimpleGraph W) (x : W) := Moment.erase H (· = x)

/-- Every neighbour now has to respect the very same chosen colour. -/
def guard (H : SimpleGraph W) (A : W → Ink → Prop) (x : W) (c : Ink) (j : W) (t : Ink) :=
  j ≠ x → A j t ∧ (H.Adj x j → c ≠ t)

def put (r : W → Ink) (x : W) (c : Ink) (j : W) := if j = x then c else r j

theorem drop_ok (h : Vertex.Proper H p) : Vertex.Proper (drop H i) p :=
  fun _ _ e => h e.2.2

theorem descend (ok : Vertex.Proper H r) (allow : ∀ i, A i (r i)) (x : W) :
    Vertex.Proper (drop H x) (put r x (p x)) ∧
    ∀ j, guard H A x (r x) j (put r x (p x) j) := by
  constructor
  · intro j k e
    rw [put,put,ite_eq_right e.1,ite_eq_right e.2.1]
    exact ok e.2.2
  intro j u
  rw [put,ite_eq_right u]
  exact ⟨allow _,fun a => ok a⟩

theorem restore (own : A i c) (ok : Vertex.Proper (drop H i) r)
    (allow : ∀ j, guard H A i c j (r j)) :
    Vertex.Proper H (put r i c) ∧ ∀ j, A j (put r i c j) := by
  constructor
  · intro j k adj
    unfold put
    split_ifs with a b b
    · exact (adj.ne (a.trans b.symm)).elim
    · subst j
      exact (allow k b).2 adj
    · subst k
      exact ((allow j a).2 adj.symm).symm
    exact ok (show (drop H i).Adj j k from ⟨a,b,adj⟩)
  intro j
  unfold put
  split
  · next e => exact e.symm ▸ own
  next e => exact (allow _ e).1

theorem include_site (own : A i c) (w : Within (drop H i) p q (guard H A i c) n) :
    Within H p q A (n+1) := by
  obtain ⟨r,h,u,B,size,mem⟩ := w
  obtain ⟨ok,v⟩ := restore own h u
  refine ⟨_,ok,v,insert i B,(Finset.card_insert_le _ _).trans (Nat.add_le_add_right size 1),?_⟩
  intro j y
  by_cases e : j = i
  · exact Finset.mem_insert.mpr (.inl e)
  rw [put,ite_eq_right e] at y
  exact Finset.mem_insert_of_mem (mem j y)

/-- Every successful repair has a successful child on any selected path.
Conversely a child carries enough information to rebuild an actual field. -/
theorem branch (b : Blocked H p q A S) :
    Within H p q A (n+1) ↔
      ∃ i ∈ S, ∃ c, Outside p q i c ∧ A i c ∧ Within (drop H i) p q (guard H A i c) n := by
  constructor
  · rintro ⟨r,h,u,B,size,mem⟩
    obtain ⟨j,onPath,diff⟩ := b.witness h u
    obtain ⟨ok,v⟩ := descend (p := p) h u j
    have inB := mem j diff
    have bound : (B.erase j).card ≤ n := by
      rw [Finset.card_erase_of_mem inB]
      omega
    refine ⟨j,onPath,_,diff,u _,_,ok,v,B.erase j,bound,?_⟩
    intro k outside
    by_cases e : k = j
    · subst k
      exact (outside.1 (ite_eq_left rfl)).elim
    rw [put,ite_eq_right e] at outside
    exact Finset.mem_erase.mpr ⟨e,mem _ outside⟩
  rintro ⟨_,_,_,_,legal,w⟩
  exact include_site legal w

end
end FourColor.Augment.Local.Port.Dual.Moment.Weave
