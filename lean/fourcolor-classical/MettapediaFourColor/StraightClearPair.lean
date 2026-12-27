import MettapediaFourColor.StraightLift
import MettapediaFourColor.StraightDifferenceBudget

/-!
# Where a component of a reopened rigid colouring can go
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

namespace Strip
variable (s : Strip G 1)

variable {s} (t : s.Seat) {q : s.Label → Ink}

/-- A component avoiding all four tips lifts in its entirety.
If all pairs are connected on the quotient, such a component
can only use the pair complementary to the two tip colours. -/
theorem clear_pair {r : V} {d : Ink} (solid : Rigid.Solid s.quotient q)
    (nz : d ≠ 0) (off : s.Off r) (clear : (s.window t).Clear (q ∘ s.label) d r)
    (ok : Vertex.Proper s.quotient q)
    (ub : q (s.label (s.l 0)) ≠ q (s.label s.last)) :
    d = q (s.label (s.l 0)) + q (s.label (s.l 1)) ∧
    (Vertex.chains s.opened (q ∘ s.label) d).Reachable r s.last := by
  let p := q ∘ s.label
  have pair (x : V) (e : p x = p r ∨ p x = p r + d) :
      (Vertex.chains s.opened p d).Reachable r x := by
    have ne : p r ≠ p r + d := fun h =>
      nz (add_left_cancel (h.symm.trans (add_zero _).symm))
    have h := solid (p r) (p r + d) ne (s.label r) (s.label x) (.inl rfl) e
    rw [← add_assoc,ink_twice,zero_add] at h
    exact (lifts t clear off).mp h
  have x := exposed t (s.read q ok)
  have uj : p (s.l 0) ≠ p (s.l 1) := x.1 (s.window t).uj
  have jb : p (s.l 1) ≠ p s.last := x.1 (s.window t).jb
  have a : ¬(p (s.l 0) = p r ∨ p (s.l 0) = p r + d) := fun h =>
    clear.1 (pair _ h)
  have b : ¬(p (s.l 1) = p r ∨ p (s.l 1) = p r + d) := fun h =>
    clear.2.2.1 (pair _ h)
  have l := (show ∀ x y z u d : Ink, d ≠ 0 → x ≠ y → x ≠ z → y ≠ z →
      ¬(x = u ∨ x = u + d) → ¬(y = u ∨ y = u + d) →
      d = x + y ∧ (z = u ∨ z = u + d) by decide +kernel)
    _ _ _ _ _ nz uj ub jb a b
  exact ⟨l.1,pair _ l.2⟩

open Rigid

include t in
theorem reach_roots {d : Ink} (solid : Solid s.quotient q)
    (ok : Vertex.Proper s.quotient q)
    (ub : q (s.label (s.l 0)) ≠ q (s.label s.last))
    (nz : d ≠ 0) (r : List V) (u : s.l 0 ∈ r) (v : s.r 0 ∈ r)
    (j : ∃ x ∈ r, (Vertex.chains s.opened (q ∘ s.label) d).Reachable x (s.l 1))
    (k : ∃ x ∈ r, (Vertex.chains s.opened (q ∘ s.label) d).Reachable x (s.r 1))
    (b : d = q (s.label (s.l 0)) + q (s.label (s.l 1)) → s.last ∈ r) :
    Roots (Vertex.chains s.opened (q ∘ s.label) d) (s.c 0 :: s.c 1 :: r) := by
  intro x
  by_cases off : s.Off x
  · have pick : ∃ i ∈ r, (Vertex.chains s.opened (q ∘ s.label) d).Reachable i x := by
      by_contra miss
      have clear : (s.window t).Clear (q ∘ s.label) d x := by
        obtain ⟨a,m,e⟩ := j
        obtain ⟨h,n,f⟩ := k
        exact ⟨fun y => miss ⟨_,u,y.symm⟩,fun y => miss ⟨_,v,y.symm⟩,
          fun y => miss ⟨_,m,e.trans y.symm⟩,fun y => miss ⟨_,n,f.trans y.symm⟩⟩
      have a := clear_pair t solid nz off clear ok ub
      exact miss ⟨_,b a.1,a.2.symm⟩
    obtain ⟨y,h,e⟩ := pick
    exact ⟨y,by simp [h],e⟩
  unfold Off at off
  push Not at off
  obtain ⟨i,m,rfl⟩ := off
  exact ⟨_,by interval_cases i <;> simp,.refl _⟩

end Strip

end
end FourColor.Augment.Local.Straight
