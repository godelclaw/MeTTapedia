import MettapediaFourColor.LocalPortSevenShort
import MettapediaFourColor.LocalPortHeptagon
import MettapediaFourColor.LocalPortWindowName

/-!
# Words from tours on one heptagon

Membership requires a complete reachable colouring. Numbering the
rim from another position or relabelling the colours preserves the
physical tour problem.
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

open RimWord Seven
variable {d : I → G.Dart} {w : W}
namespace Cycle

def Offered (D : Data G) (u : Face D) (m : G.Dart) (f : Sym2 V → Ink)
    (d : I → G.Dart) (w : W) :=
  ∃ p, Here D u m f p ∧ word D d p = w

def Few (D : Data G) (u : Face D) (m : G.Dart) (f : Sym2 V → Ink) :=
  ((rim D u).filter (Visit D u m f)).card ≤ 3

include sphere in
theorem seen (g : Geometry G) (c : Cycle D u d) (i : I) (h : Seen (Offered D u m f d) i) :
    d i ∈ (rim D u).filter (Visit D u m f) := by
  obtain ⟨_,⟨p,t,rfl⟩,free⟩ := h
  exact Finset.mem_filter.mpr ⟨(on_rim _).mpr (c.mem i),Here.visit sphere g c t free⟩

include sphere in
theorem Few.short (g : Geometry G) (c : Cycle D u d) (few : Few D u m f) :
    Seven.Short (Offered D u m f d) := by
  have bound (i j k l) (a : Seen (Offered D u m f d) i) (b : Seen (Offered D u m f d) j)
      (e : Seen (Offered D u m f d) k) (t : Seen (Offered D u m f d) l) :
      ({i,j,k,l} : Finset I).card ≤ 3 := by
    have le : ({i,j,k,l} : Finset I).image d ⊆ (rim D u).filter (Visit D u m f) := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      apply seen sphere g c
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl|rfl <;> assumption
    rw [← Finset.card_image_of_injective _ c.inj]
    exact (Finset.card_le_card le).trans few
  refine ⟨bound,?_,?_⟩
  · rintro w a i P ⟨p,r,rfl⟩ ask
    obtain ⟨q,h,c⟩ := Here.ask sphere g c r ask
    exact ⟨_,⟨q,h,rfl⟩,c⟩
  intro w v a
  by_contra n
  have haveAll (i : I) : Seen (Offered D u m f d) i :=
    ⟨_,v,a,fun j _ h => n ⟨j,h.symm⟩⟩
  have low := bound 0 1 2 3 (haveAll _) (haveAll _) (haveAll _) (haveAll _)
  revert low
  decide +kernel

theorem Offered.root (x : Offered D u m f d w) (i : I) :
    Offered D u m f (fun l => d (i+l)) (fun l => w (i+l)) := by
  obtain ⟨_,h,rfl⟩ := x
  exact ⟨_,h,rfl⟩

include sphere in
theorem Offered.rename (g : Geometry G) (x : Offered D u m f d w) (a b : Ink) :
    Offered D u m f d (Equiv.swap a b ∘ w) := by
  obtain ⟨_,h,rfl⟩ := x
  exact ⟨_,Here.swap sphere g h a b,rfl⟩

include sphere in
theorem Offered.proper (g : Geometry G) (c : Cycle D u d)
    (x : Offered D u m f d w) : Proper w := by
  obtain ⟨p,h,rfl⟩ := x
  exact fun l => h.proper (Cycle.pair sphere g c l)

end Cycle

end
end FourColor.Augment.Local.Port.Dual
