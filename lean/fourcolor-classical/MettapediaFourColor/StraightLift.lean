import MettapediaFourColor.StraightProject

/-!
# Lifting a component that avoids the four paired sites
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

variable {s} (t : s.Seat) {q : s.Label → Ink} {d : Ink} {r : V}
  (away : (s.window t).Clear (q ∘ s.label) d r) (off : s.Off r)
include away

theorem alone {v w : V} (o : s.Off v)
    (reach : (Vertex.chains s.opened (q ∘ s.label) d).Reachable r v)
    (same : s.label v = s.label w) : v = w := by
  rcases s.grouped.mp same with h|⟨k,m,_⟩
  · exact h
  have n : (k : ℕ) ≤ 1 := by omega
  rcases m with e|e|e
  · exact (o k n e.symm).elim
  · rw [e] at reach
    rcases (show (k : ℕ) = 0 ∨ (k : ℕ) = 1 by omega) with j|j <;> rw [j] at reach
    · exact (away.1 reach).elim
    exact (away.2.2.1 reach).elim
  rw [e] at reach
  rcases (show (k : ℕ) = 0 ∨ (k : ℕ) = 1 by omega) with j|j <;> rw [j] at reach
  · exact (away.2.1 reach).elim
  exact (away.2.2.2 reach).elim

include off

theorem lifts {v : V} :
    (Vertex.chains s.quotient q d).Reachable (s.label r) (s.label v) ↔
      (Vertex.chains s.opened (q ∘ s.label) d).Reachable r v := by
  constructor
  · have aux {a : s.Label} (h : (Vertex.chains s.quotient q d).Reachable (s.label r) a) :
        ∃ x, s.Off x ∧ (Vertex.chains s.opened (q ∘ s.label) d).Reachable r x ∧
          s.label x = a := by
      rw [reachable_iff_reflTransGen] at h
      induction h with
      | refl => exact ⟨r,off,.refl _,rfl⟩
      | tail _ e ih =>
        obtain ⟨x,ox,path,ex⟩ := ih
        obtain ⟨i,j,h,ei,ej⟩ := (edge_iff t).mp e.1
        obtain rfl := alone t away ox path (ex.trans ei.symm)
        have edge : (Vertex.chains s.opened (q ∘ s.label) d).Adj x j :=
          ⟨h,by simpa only [Function.comp_apply,ei,ej] using e.2⟩
        exact ⟨j,h.2.2,path.trans edge.reachable,ej⟩
    intro h
    obtain ⟨x,ox,path,same⟩ := aux h
    obtain rfl := alone t away ox path same
    exact path
  intro h
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .refl _
  | @tail i j _ e ih =>
    exact ih.trans (show (Vertex.chains s.quotient q d).Adj (s.label i) (s.label j) from
      ⟨(edge_iff t).mpr ⟨i,j,e.1,rfl,rfl⟩,e.2⟩).reachable

theorem flip_lifts : Vertex.flip s.quotient q d (s.label r) ∘ s.label =
    Vertex.flip s.opened (q ∘ s.label) d r := by
  funext x
  simp only [Function.comp_apply,Vertex.flip,lifts t away off]

end Strip

end
end FourColor.Augment.Local.Straight
