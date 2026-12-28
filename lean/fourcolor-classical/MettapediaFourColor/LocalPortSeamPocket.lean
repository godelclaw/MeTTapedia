import MettapediaFourColor.LocalPortSeamPath
import MettapediaFourColor.LocalPortRimTransport
import MettapediaFourColor.StraightPoleFifthPlace

/-!
# Every pentagonal seam gives a movable exterior position
-/
namespace FourColor.Augment.Local.Port.Wheel.Layout
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k : ℕ} [NeZero k] (L : Layout n k)
variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)
  (ord : L.Ordered)

local notation "Z" => L.z geo d degree profile ord
local notation "J" => puncture G d.fst

open RimStep

theorem tracks : Tracks J Z := by
  intro j
  obtain ⟨i,h⟩ := L.forward geo d degree profile ord j
  exact ⟨(L.outermost geo d degree profile ord j).1,
    (L.outermost geo d degree profile ord (j+1)).1,(Corner.rotate R geo.triangular h).1.symm⟩

theorem pocket (i : Index n) (five : G.degree (Z (L.start i)) = 5) :
    ∃ t, Pocket J Z (L.start i) t ∧ (J).Adj (Z (L.start i-1)) t ∧ (J).Adj t (Z (L.start i+1)) := by
  obtain ⟨a,b,c⟩ := L.seam_path geo d degree profile ord i
  let j := L.start i
  let e : G.Dart := ⟨(Z j,Z (j-1)),a.1⟩
  let u : Fin 5 → W := WheelNeighborhood.neighbor R e
  obtain ⟨one,two,three,r,l⟩ := Straight.Surround.five_sites geo five a b c
  have inj : Function.Injective u :=
    WheelNeighborhood.neighbor_injective R e geo.cyclic five (by decide)
  have out : u 4 ∉ core G d.fst := by
    intro inside
    rcases L.seam_in geo d degree profile ord i _ l.1 inside with eq|eq
    · exact (show (4 : Fin 5) ≠ 1 by decide) (inj (eq.trans one.symm))
    exact (show (4 : Fin 5) ≠ 2 by decide) (inj (eq.trans two.symm))
  refine ⟨u 4,⟨⟨fun _ h => L.separate geo d degree profile ord h,
    (L.outermost geo d degree profile ord _).1,out,l.1⟩,L.tracks geo d degree profile ord,?_⟩,
    ⟨(L.outermost geo d degree profile ord _).1,out,(Corner.rotate R geo.triangular l).1.symm⟩,
    out,(L.outermost geo d degree profile ord _).1,(Corner.rotate R geo.triangular r).1.symm⟩
  intro x link
  obtain ⟨s,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 5) five link.2.2
  fin_cases s
  · exact .inr (.inl rfl)
  · exact (link.2.1 (one.symm ▸ (show petal R d (-(i-1)) ∈ core G d.fst from
      .inr (petal_adjacent R d _)))).elim
  · exact (link.2.1 (two.symm ▸ (show petal R d (-i) ∈ core G d.fst from
      .inr (petal_adjacent R d _)))).elim
  · exact .inr (.inr three)
  exact .inl rfl

end
end FourColor.Augment.Local.Port.Wheel.Layout
