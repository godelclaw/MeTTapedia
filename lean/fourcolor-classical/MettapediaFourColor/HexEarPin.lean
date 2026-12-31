import MettapediaFourColor.HexEarShort

/-!
# Every narrow site on a sufficiently large side is movable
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

variable [Finite W] [H.LocallyFinite] (geo : WheelGeometricDomain.Data ρ)
  (s : Fence H A B z) (solid : Solid H A) (large : 3 ≤ A.ncard)
include geo s solid large

theorem no_diameter (i : Fin 6) (n : x ∈ A)
    (a : H.Adj (z i) x) (b : H.Adj (z (i + 3)) x) : False := by
  obtain ⟨t,m,w⟩ := diametric s geo i n a b
  exact Nat.not_succ_le_self 2 (large.trans (arc_small (i := i) geo s solid m w))

theorem pin (r : Ribbon H A z) (i : Fin 6) (n : ¬ Wide H A z i) :
    ∃ x, Pivot H A z i x := by
  obtain ⟨x,g,b⟩ := r.bond i
  have one {y} (h : y ∈ near H A (z i)) : y = x :=
    Classical.byContradiction fun k => n ⟨y,h,x,g,k⟩
  obtain ⟨v,m,l⟩ := r.bond (i - 1)
  rw [sub_add_cancel] at l
  have eq := one l
  subst v
  refine ⟨x,g.1,g.2,fun _ h a => one ⟨h,a⟩,m.2,b.2,?_⟩
  intro j a
  have all : ∀ i j : Fin 6, j = i + 3 ∨ j = i - 1 + 3 ∨ j + 3 = i + 1 ∨
      j = i ∨ i = j + 1 ∨ j = i + 1 := by decide +kernel
  rcases all i j with rfl|rfl|e|o
  · exact (no_diameter geo s solid large i g.1 g.2 a).elim
  · exact (no_diameter geo s solid large (i - 1) g.1 m.2 a).elim
  · exact (no_diameter geo s solid large j g.1 a (by rw [e]; exact b.2)).elim
  exact o

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
