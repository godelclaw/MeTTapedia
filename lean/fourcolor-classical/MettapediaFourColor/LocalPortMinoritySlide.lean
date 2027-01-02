import MettapediaFourColor.LocalPortMinorityPanel

/-!
# A split slides across an equal pair of end colours

Shift both five-letter words one position. If the two dropped
colours are equal, each word keeps exactly the same colours. The
new closing edge compares old neighbours.
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Fifths
open Board

def swapEnds (k : Id) (d : Fin 10) := if k = 4 then d + 5 else d
abbrev End (d : Fin 10) := d = 0 ∨ d = 5
abbrev Aligned (k : Id) (w : Rim) := w (start k) = w (start k + 5)

theorem shift_read {w : Rim} {k : Id} (same : Aligned k w) (d : Fin 10) (hd : End d) (i : Id) :
    w (site (k+1) (swapEnds k d) i) = w (site k d (i+1)) := by
  have move : ∀ (k : Id) d, End d → ∀ i,
      site (k+1) (swapEnds k d) i = site k d (i+1) ∨
      (site (k+1) (swapEnds k d) i = start k ∧ site k d (i+1) = start k + 5) ∨
      (site (k+1) (swapEnds k d) i = start k + 5 ∧ site k d (i+1) = start k) := by
    decide +kernel
  rcases move k d hd i with eq|⟨a,b⟩|⟨a,b⟩
  · rw [eq]
  · rw [a,b]; exact same
  rw [a,b]; exact same.symm

theorem shift_panel {w : Rim} {k : Id} (ok : Proper w) (same : Aligned k w)
    (d : Fin 10) (hd : End d) :
    Panel (k+1) (swapEnds k d) w ↔ Panel k d w := by
  have both := shift_read same d hd
  have after : site k d 1 = site k d 0 + 1 :=
    (show ∀ k d, site k d 1 = site k d 0 + 1 by decide +kernel) _ _
  have last : site k d 4 + 1 = site (k+1) (swapEnds k d) 4 :=
    (show ∀ k d, End d → site k d 4 + 1 = site (k+1) (swapEnds k d) 4 by decide +kernel) k d hd
  have backup : w (site (k+1) (swapEnds k d) 4) = w (site k d 0) := both 4
  have front : w (site (k+1) (swapEnds k d) 0) = w (site k d 1) := both 0
  constructor
  · intro p
    have ne := ok (site k d 4)
    rw [last,backup] at ne
    refine ⟨ne.symm,fun c => ?_⟩
    obtain ⟨i,hi⟩ := p.2 c
    exact ⟨i+1,(both i).symm.trans hi⟩
  intro p
  refine ⟨?_,fun c => ?_⟩
  · rw [front,backup,after]
    exact (ok _).symm
  obtain ⟨i,hi⟩ := p.2 c
  exact ⟨i-1,(both _).trans (by rwa [sub_add_cancel])⟩

theorem slide {w : Rim} {k : Id} (same : Aligned k w) :
    Pairing k w ↔ Pairing (k+1) w := by
  by_cases ok : Proper w
  · have l := shift_panel ok same 0 (Or.inl rfl)
    have r := shift_panel ok same 5 (Or.inr rfl)
    by_cases edge : k = 4
    · simp only [swapEnds,edge,↓reduceIte,zero_add,show (5+5 : Fin 10) = 0 by decide] at l r
      subst k
      exact and_congr Iff.rfl (and_comm.trans (and_congr r.symm l.symm))
    simp only [swapEnds,edge,↓reduceIte] at l r
    exact and_congr Iff.rfl (and_congr l.symm r.symm)
  simp [Pairing,ok]

theorem far (k : Id) (w : Rim) :
    Test true (k-1) w ↔ Pairing k w ∧ Aligned (k-1) w := by
  have step (e : Aligned (k-1) w) := slide e
  simp only [sub_add_cancel] at step
  constructor
  · intro h
    exact ⟨(step (h.2 rfl)).mp h.1,h.2 rfl⟩
  exact fun h => ⟨(step h.2).mpr h.1,fun _ => h.2⟩

end Fifths

end
end FourColor.Augment.Local.Port.Dual.Minority
