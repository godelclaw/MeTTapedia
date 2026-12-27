import MettapediaFourColor.StraightWindowDisk
import MettapediaFourColor.StraightProject

/-!
# Reading a second paired exterior back on the very same quotient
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

open Window
variable {s} (t : s.Seat) {p : V → Ink}

theorem representative (s : Strip G 1) (a : s.Label) :
    ∃ i, s.Off i ∧ s.label i = a := by
  obtain ⟨_,i,rfl⟩ := a
  by_cases h : s.Off i
  · exact ⟨i,h,rfl⟩
  unfold Off at h
  push Not at h
  obtain ⟨j,l,rfl⟩ := h
  exact ⟨_,(s.side j l).1,s.left_label l⟩

theorem pair_restore (e : (s.window t).Paired p)
    {i j} (a : s.Off i) (b : s.Off j) (same : s.label i = s.label j) : p i = p j := by
  rcases s.grouped.mp same with rfl|⟨k,h,l⟩
  · rfl
  have law : p (s.l k) = p (s.r k) := by
    fin_cases k
    exacts [e.1,e.2]
  rcases h with rfl|rfl|rfl
  · exact (a k (by omega) rfl).elim
  · rcases l with rfl|rfl|rfl
    · exact (b k (by omega) rfl).elim
    · rfl
    exact law
  rcases l with rfl|rfl|rfl
  · exact (b k (by omega) rfl).elim
  · exact law.symm
  rfl

theorem refold (ok : Vertex.Proper s.opened p) (e : (s.window t).Paired p) :
    ∃ q, Vertex.Proper s.quotient q ∧ ∀ i, s.Off i → q (s.label i) = p i := by
  choose v off rep using s.representative
  let q := p ∘ v
  have agree (i) (a : s.Off i) : q (s.label i) = p i :=
    pair_restore t e (off _) a (rep _)
  refine ⟨q,?_,agree⟩
  intro i j ij
  obtain ⟨u,w,h,rfl,rfl⟩ := (edge_iff t).mp ij
  rw [agree _ h.2.1,agree _ h.2.2]
  exact ok h

end Strip

end
end FourColor.Augment.Local.Straight
