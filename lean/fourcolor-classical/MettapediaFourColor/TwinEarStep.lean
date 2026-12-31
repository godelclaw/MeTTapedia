import MettapediaFourColor.TwinEarWide
import MettapediaFourColor.TwinEarMove

/-!
# The opposite narrow position supplies a double slide
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
open SimpleGraphDartRotation
variable {W : Type} {H : SimpleGraph W} {A B L R : Set W} {z z' : Fin 6 → W} {x y : W} {ρ : Data H}

theorem Seam.twice (e : Seam H A B z z') (p : Pivot H A z 3 x) :
    Twin.Slide H (A \ {x}) B (replace z 3 x) z' := by
  have zero : replace z 3 x 0 = z 0 := beside (by decide)
  have three : replace z 3 x 3 = x := at_pivot _ _ _
  have mid : z 3 = z' 3 := e.path 3 (by decide)
  constructor
  · have s := (p.move e.first.symm).symm
    rw [Twin.bank,← mid,Set.insert_comm]
    exact s
  · have all : Insert.insert x (A \ {x}) = A := by
      ext v
      constructor
      · rintro (rfl|m)
        · exact p.inside
        exact m.1
      intro h
      by_cases d : v = x
      · exact .inl d
      exact .inr ⟨h,d⟩
    rw [Twin.bank,zero,three,all]
    exact e.second
  · exact fun i u v => (beside v).trans (e.path i u)
  · rw [zero]; exact e.join
  · rw [three,← mid]; exact p.link.symm
  · rw [zero,← mid]
    exact short_chord e.first (by decide) (by decide)
  · rw [three]
    exact fun h => e.first.cut (.inl rfl) p.inside h.symm

theorem Seam.slide [Finite W] [H.LocallyFinite] (e : Seam H A B z z')
    (geo : WheelGeometricDomain.Data ρ) (n : ¬ Wide H A z 3) :
    ∃ S Z, Twin.Slide H S B Z z' := by
  have u := e.wide (geo.minimum_degree _)
  have site : RingCut.Site H A (Insert.insert (z' 0) B) (z 0) := by
    obtain ⟨v,h,_⟩ := u
    exact ⟨⟨v,h.1,h.2⟩,_,.inl rfl,e.join⟩
  have r := e.first.symm.ribbon geo.cyclic geo.triangular site
  obtain ⟨v,p⟩ := pivot_of_narrow geo e.first.symm r u n
  exact ⟨_,_,e.twice p⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
