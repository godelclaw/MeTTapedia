import MettapediaFourColor.LocalPortDiamondRows

/-!
# Each outer site is separate from all four centres
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

abbrev Core {W : Type} (x t y h j : W) := j = x ∨ j = t ∨ j = y ∨ j = h

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h t : W} {b : Fin 8 → W} {p q : W → Ink}

namespace Rows
variable (f : Rows R x t y h b)
include f

theorem xy [G.LocallyFinite] (geo : WheelGeometricDomain.Data R) : ¬ G.Adj x y :=
  f.top.no_chord geo 0 2 (by decide) (by decide)

theorem sep : x ≠ t ∧ x ≠ y ∧ x ≠ h ∧ t ≠ y ∧ t ≠ h ∧ y ≠ h :=
  ⟨(f.left.spoke 0).ne,fun e => (show (0:Fin 6) ≠ 2 by decide)
    (f.top.dist (a₁ := 0) (a₂ := 2) e),(f.left.spoke 1).ne,
    (f.bottom.spoke 0).ne,(f.bottom.spoke 1).ne,(f.right.spoke 0).ne⟩

theorem far [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
    (i : Fin 8) : ¬ Core x t y h (b i) := by
  have above (j : Fin 6) (u : j ≠ 0) (v : j ≠ 1) (w : j ≠ 2) :
      ¬ Core x t y h (hubs x t y b j) := by
    rintro (e|e|e|e)
    · exact u (f.top.dist (a₂ := 0) e)
    · exact v (f.top.dist (a₂ := 1) e)
    · exact w (f.top.dist (a₂ := 2) e)
    exact (f.top.spoke j).symm.ne e
  have below (j : Fin 6) (u : j ≠ 0) (v : j ≠ 1) (w : j ≠ 2) :
      ¬ Core x t y h (across y h x b j) := by
    rintro (e|e|e|e)
    · exact w (f.bottom.dist (a₂ := 2) e)
    · exact (f.bottom.spoke j).symm.ne e
    · exact u (f.bottom.dist (a₂ := 0) e)
    exact v (f.bottom.dist (a₂ := 1) e)
  have l : ¬ Core x t y h (b 6) := by
    have a : G.Adj x (b 6) := f.left.spoke 3
    rintro (e|e|e|e)
    · exact a.symm.ne e
    · exact (show (3:Fin 5) ≠ 0 by decide) (f.left.dist (a₁ := 3) (a₂ := 0) e)
    · exact f.xy geo (e ▸ a)
    exact (show (3:Fin 5) ≠ 1 by decide) (f.left.dist (a₁ := 3) (a₂ := 1) e)
  have r : ¬ Core x t y h (b 2) := by
    have a : G.Adj y (b 2) := f.right.spoke 3
    rintro (e|e|e|e)
    · exact f.xy geo (e ▸ a.symm)
    · exact (show (3:Fin 5) ≠ 1 by decide) (f.right.dist (a₁ := 3) (a₂ := 1) e)
    · exact a.symm.ne e
    exact (show (3:Fin 5) ≠ 0 by decide) (f.right.dist (a₁ := 3) (a₂ := 0) e)
  fin_cases i
  exacts [below 4 (by decide) (by decide) (by decide),below 5 (by decide) (by decide) (by decide),
    r,above 3 (by decide) (by decide) (by decide),above 4 (by decide) (by decide) (by decide),
    above 5 (by decide) (by decide) (by decide),l,below 3 (by decide) (by decide) (by decide)]

theorem sector (i : Fin 8) :
    ∃ v, Core x t y h v ∧ Corner R v (b (i + 1)) (b i) := by
  have a : Core x t y h x := .inl rfl
  have d : Core x t y h t := .inr (.inl rfl)
  have c : Core x t y h y := .inr (.inr (.inl rfl))
  have e : Core x t y h h := .inr (.inr (.inr rfl))
  fin_cases i
  exacts [⟨_,d,f.bottom.order 4⟩,⟨_,c,f.right.order 2⟩,⟨_,c,f.right.order 3⟩,
    ⟨_,e,f.top.order 3⟩,⟨_,e,f.top.order 4⟩,⟨_,a,f.left.order 2⟩,
    ⟨_,a,f.left.order 3⟩,⟨_,d,f.bottom.order 3⟩]

theorem account {j s u} (a : Core x t y h j) (off : ¬Core x t y h s)
    (out : ¬Core x t y h u) (c : Corner R j u s) :
    ∃ i, b i = s ∧ b (i + 1) = u := by
  simp only [Core,not_or] at off out
  rcases a with rfl|rfl|rfl|rfl
  · obtain ⟨i,l,r⟩ := f.left.account c
    fin_cases i
    exacts [(off.2.1 l.symm).elim,(off.2.2.2 l.symm).elim,⟨5,l,r⟩,⟨6,l,r⟩,(out.2.1 r.symm).elim]
  · obtain ⟨i,l,r⟩ := f.bottom.account c
    fin_cases i
    exacts [(off.2.2.1 l.symm).elim,(off.2.2.2 l.symm).elim,(off.1 l.symm).elim,
      ⟨7,l,r⟩,⟨0,l,r⟩,(out.2.2.1 r.symm).elim]
  · obtain ⟨i,l,r⟩ := f.right.account c
    fin_cases i
    exacts [(off.2.2.2 l.symm).elim,(off.2.1 l.symm).elim,⟨1,l,r⟩,⟨2,l,r⟩,(out.2.2.2 r.symm).elim]
  obtain ⟨i,l,r⟩ := f.top.account c
  fin_cases i
  exacts [(off.1 l.symm).elim,(off.2.1 l.symm).elim,(off.2.2.1 l.symm).elim,
    ⟨3,l,r⟩,⟨4,l,r⟩,(out.1 r.symm).elim]

end Rows

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
