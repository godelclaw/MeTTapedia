import MettapediaFourColor.LocalPortZigzagLabels

/-!
# The missing-colour obstruction lasts through every number of rings
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {x a b : Colour} {l r : Ribbon} {n : ℕ}

def mate (c d : Colour) : Colour := -c-d

theorem Line.frozen (h : Line a b l r) (s : x ∉ l) (t : x ∉ r) :
    (x = a → l = r) ∧ (x ≠ a → mate x a :: r = l ++ [mate x b]) := by
  induction h with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | @step i j u v w p q z _ ih =>
    rw [List.mem_cons,not_or] at s t
    obtain ⟨fixed,moved⟩ := ih s.2 t.2
    have z1 : x = i → w = v ∧ x = j := by
      intro h
      rcases z.2 with f|f
      · exact ⟨f.1,h.trans f.2.symm⟩
      exact (t.1 (h.trans f.1.symm)).elim
    have z2 : x ≠ i → x ≠ j ∧ mate x i = v ∧ mate x j = w :=
      (show ∀ x i j v w, Cell i v w j → x ≠ v → x ≠ w → x ≠ i →
        x ≠ j ∧ mate x i = v ∧ mate x j = w by unfold Cell mate; decide +kernel)
        _ _ _ _ _ z s.1 t.1
    constructor
    · intro e
      rw [(z1 e).1,fixed (z1 e).2]
    intro e
    obtain ⟨h,f,k⟩ := z2 e
    rw [f,← k,moved h,List.cons_append]

theorem Row.binary (h : Row l r) (s : x ∉ l) : r = l ∨ r = l.rotate 1 := by
  have t : x ∉ r := fun v => s (h.perm.mem_iff.mpr v)
  obtain ⟨a,u⟩ := h
  obtain ⟨f,m⟩ := u.frozen s t
  by_cases e : x = a
  · exact .inl (f e).symm
  right
  have h := m e
  cases l with
  | nil => exact (List.cons.inj h).2
  | cons i l =>
    rw [List.cons_append] at h
    obtain ⟨g,b⟩ := List.cons.inj h
    rw [b,g,List.rotate_cons_succ,List.rotate_zero]

theorem Passage.binary (h : Passage n l r) (s : x ∉ l) : ∃ k, r = l.rotate k := by
  induction h with
  | nil => exact ⟨0,(List.rotate_zero _).symm⟩
  | step t _ ih =>
    obtain ⟨k,e⟩ := ih (fun v => s (t.perm.mem_iff.mpr v))
    rcases t.binary s with q|q
    · exact ⟨k,by rw [e,q]⟩
    exact ⟨1+k,by rw [e,q,List.rotate_rotate]⟩

theorem order_matters (n : ℕ) : ¬Passage n [0,0,1,1] [0,1,0,1] := by
  intro p
  obtain ⟨k,h⟩ := p.binary (x := 2) (by decide)
  rw [← List.rotate_mod] at h
  exact (show ∀ i : Fin 4, ([0,1,0,1] : Ribbon) ≠ [0,0,1,1].rotate i.val by
    decide +kernel) ⟨k%4,by omega⟩ h

end Zigzag

end
end FourColor.Augment.Local.Port.Height
