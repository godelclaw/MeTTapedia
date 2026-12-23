import MettapediaFourColor.LocalPortOmit
import MettapediaFourColor.LocalPortPentagonClose

/-!
# Missed openings on hexagons and heptagons

On a hexagon remove the requested site from the list of sites. On
a heptagon omit two consecutive requests. Failure to reach any of
the requested sites is equivalent to a pentagon obstruction on the
other five, with the original field supplying the common colouring.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

open RimWord

variable {k : ℕ} [NeZero k] {d : Fin k → G.Dart} {a : Ink} {i j : Fin k}

namespace Cycle


open PlanarCuts
include sphere

section Six

variable {v : Fin 6 → G.Dart}

/-- The current hexagon is indexed so the target lies at position 5. -/
theorem six_iff (g : Geometry G) (c : Cycle D u v) (start : Model D u p m f)
    (size : (rim D u).card = 6) :
    ¬Visit D u m f (v 5) ↔
      Pentagon (disk D u) p (outer D ∘ v) ![0,1,2,3,4] := by
  let s : Fin 5 → Fin 6 := ![0,1,2,3,4]
  have away (l) : l ∉ Set.range s ↔ l = 5 := by
    revert l
    simp only [Set.mem_range,s]
    decide +kernel
  have rest : CliqueRest D u v s := by
    intro i j h e ne
    exact (ne (((away _).mp h).trans ((away _).mp e).symm)).elim
  have test := cover_iff sphere g c start ⟨_,(away _).mpr rfl⟩ rest
  constructor
  · intro miss
    refine ⟨planar sphere c g,start.proper,?_,test.mpr ?_⟩
    · unfold FiveSites Ordered
      decide +kernel
    intro l y a
    obtain rfl := (away _).mp y
    obtain ⟨t,h⟩ := a
    exact miss ⟨t,h.last.2,(relay_iff sphere g start size.le).mp h⟩
  rintro h ⟨t,_,e⟩
  exact test.mp h.full 5 ((away _).mpr rfl) ⟨t,(relay_iff sphere g start size.le).mpr e⟩

end Six

section Seven

variable {v : Fin 7 → G.Dart}

/-- The requested sites are the two omitted consecutive positions. -/
theorem seven_iff (g : Geometry G) (c : Cycle D u v) (start : Model D u p m f) :
    (¬Access D u m f (v 5) ∧ ¬Access D u m f (v 6)) ↔
      Pentagon (disk D u) p (outer D ∘ v) ![0,1,2,3,4] := by
  let s : Fin 5 → Fin 7 := ![0,1,2,3,4]
  have away (l) : l ∉ Set.range s ↔ l = 5 ∨ l = 6 := by
    revert l
    simp only [Set.mem_range,s]
    decide +kernel
  have rest : CliqueRest D u v s := by
    intro i j h e ne
    rcases (away _).mp h with rfl|rfl <;> rcases (away _).mp e with rfl|rfl
    · exact (ne rfl).elim
    · exact c.pair sphere g 5
    · exact (c.pair sphere g 5).symm
    exact (ne rfl).elim
  have test := cover_iff sphere g c start ⟨5,(away _).mpr (.inl rfl)⟩ rest
  constructor
  · intro miss
    refine ⟨planar sphere c g,start.proper,?_,test.mpr ?_⟩
    · unfold FiveSites Ordered
      decide +kernel
    intro l y
    rcases (away _).mp y with rfl|rfl
    · exact miss.1
    exact miss.2
  intro h
  exact ⟨test.mp h.full 5 ((away _).mpr (.inl rfl)),
    test.mp h.full 6 ((away _).mpr (.inr rfl))⟩

end Seven

end Cycle

end
end FourColor.Augment.Local.Port.Dual
