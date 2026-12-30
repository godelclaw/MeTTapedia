import MettapediaFourColor.LocalPortLoomChains

/-!
# When a one-round repair of an opened vertex is possible
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G H : SimpleGraph V} {p q : V → Ink} {s : Ink} {x : V}

def Same (s x y : Ink) := y = x ∨ y = x + s
instance (s x y : Ink) : Decidable (Same s x y) := by unfold Same; infer_instance

private theorem side {a b d : Ink} (e : Shift s a b) : Same s d a ↔ Same s d b :=
  (show ∀ v w t z : Ink, v = w ∨ v + t = w →
    (v = z ∨ v = z+t ↔ w = z ∨ w = z+t) by decide +kernel) _ _ _ _ e

/-- Let the start be proper on a subgraph H and off x in G. If a
complete G-colouring can be obtained by a shift off x and a free choice
at x, then a G-colouring is reachable in just two rounds on H. -/
theorem one_open (sub : H ≤ G) (ok : Vertex.Proper H p) (finish : Vertex.Proper G q)
    (outside : ∀ i j, G.Adj i j → i ≠ x → j ≠ x → p i ≠ p j)
    (nz : s ≠ 0) (e : ∀ i, i ≠ x → Shift s (p i) (q i)) :
    ∃ r, Vertex.Proper G r ∧ Rounds H 2 p r := by
  classical
  by_cases a : Same s (q x) (p x)
  · refine ⟨q,finish,s,q,⟨nz,fun ⦃_ _⦄ h => finish (sub h),?_⟩,
      s,q,⟨nz,fun ⦃_ _⦄ h => finish (sub h),fun _ => .inl rfl⟩,rfl⟩
    intro i
    by_cases b : i = x
    · subst i
      exact (show ∀ u v t : Ink, u = v ∨ u = v+t → u = v ∨ u+t = v by decide +kernel) _ _ _ a
    · exact e i b
  let t (i : V) := if Same s (q x) (p i) then q i else p i
  have first (i) : Shift s (p i) (t i) := by
    unfold t
    split
    next h => exact e i (fun b => a (b ▸ h))
    next => exact .inl rfl
  have both {i j : V} (ij : G.Adj i j) (u : p i ≠ p j) : t i ≠ t j := by
    have si := side (d := q x) (first i)
    have sj := side (d := q x) (first j)
    intro bad
    rw [bad] at si
    have same := si.trans sj.symm
    unfold t at bad
    by_cases w : Same s (q x) (p i)
    · simp only [w,same.mp w,↓reduceIte] at bad
      exact finish ij bad
    · simp only [w,mt same.mpr w,↓reduceIte] at bad
      exact u bad
  let r (i : V) := if i = x then q x else t i
  have clear (i) (adj : G.Adj x i) : q x ≠ t i := by
    unfold t
    split
    · exact finish adj
    next h => exact fun b => h (.inl b.symm)
  have last : Vertex.Proper G r := by
    intro i j ij
    unfold r
    split_ifs with b c c
    · exact (ij.ne (b.trans c.symm)).elim
    · subst i; exact clear _ ij
    · subst j; exact (clear _ ij.symm).symm
    · exact both ij (outside i j ij b c)
  have ne : p x + q x ≠ 0 :=
    (show ∀ i j : Ink, ¬(i = j ∨ i = j+s) → i + j ≠ 0 from
      fun _ _ h z => h (.inl ((show ∀ u v : Ink, u + v = 0 → u = v by decide +kernel) _ _ z))) _ _ a
  refine ⟨r,last,s,t,⟨nz,fun ⦃_ _⦄ ij => both (sub ij) (ok ij),first⟩,
    p x + q x,r,⟨ne,fun ⦃_ _⦄ ij => last (sub ij),?_⟩,rfl⟩
  intro i
  by_cases b : i = x
  · subst i
    right
    simp only [t,r,a,↓reduceIte]
    exact (show ∀ u v : Ink, u + (u+v) = v by decide +kernel) _ _
  · left; simp only [r,b,↓reduceIte]

end
end FourColor.Augment.Local.Port.Vertex.Loom
