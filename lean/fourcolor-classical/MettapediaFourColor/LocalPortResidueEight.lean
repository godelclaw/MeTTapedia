import MettapediaFourColor.LocalPortResidueNine
import MettapediaFourColor.LocalPortResidueWidth

/-!
# Closure for eight linked groups after any schedule

The sharper obstruction uses the same fixed point. Only the
counting argument has changed.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type*} {W U : Submodule K (I → K)} {F T : Finset I}
  {i j k : I} {a b : K}

theorem eight [Finite I] (s : Stable W F) (sub : T ⊆ F) (small : Width W T 8) :
    Works W T ↔ Live W T := by
  constructor
  · rintro ⟨x,p,h⟩ i hi
    exact ⟨x,p,h i hi⟩
  intro l
  by_contra h
  obtain ⟨S,u,b⟩ := extract h
  have large := b.nine (b.cap (u.trans sub) s) (fun i hi => l i (u hi))
  have few := small S u b.separate
  omega

theorem eight_after [Finite I] (t : Tighten F W U) (s : Stable U F)
    (r : Schedule U F T) (small : Width U T 8) :
    Works W F ↔ Live U T := by
  rw [← t.works,← eight s r.sub small]
  constructor
  · rintro ⟨x,p,h⟩
    exact ⟨x,p,fun i hi => h i (r.sub hi)⟩
  rintro ⟨x,p,h⟩
  obtain ⟨z,u,hz,_⟩ := r.lift p h
  exact ⟨z,u,hz⟩

theorem nine_needed [Finite I] (t : Tighten F W U) (s : Stable U F)
    (r : Schedule U F T) (h : ¬ Works W F) (l : Live U T) :
    ∃ B ⊆ T, 9 ≤ B.card ∧ Block U B ∧ Cap U B ∧ ¬ PairMove U B := by
  have bad : ¬ Works U T := by
    rintro ⟨x,p,hx⟩
    obtain ⟨z,u,hz,_⟩ := r.lift p hx
    exact h (t.works.mp ⟨z,u,hz⟩)
  obtain ⟨B,m,b⟩ := extract bad
  have cap := b.cap (m.trans r.sub) s
  exact ⟨B,m,b.nine cap (fun i hi => l i (m hi)),b,cap,b.no_pair⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
