import MettapediaFourColor.HexEarAutomatic

/-!
# Identifying the only neighbour at a movable tip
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

/-- The vertex replacing position i has exactly the required contacts
on the cycle, and i has no other neighbour on the chosen side. -/
structure Pivot (H : SimpleGraph W) (A : Set W) (z : Fin 6 → W) (i : Fin 6) (x : W) :
    Prop where
  inside : x ∈ A
  link : H.Adj (z i) x
  unique : ∀ ⦃v⦄, v ∈ A → H.Adj (z i) v → v = x
  before : H.Adj (z (i - 1)) x
  after : H.Adj (z (i + 1)) x
  rim : ∀ j, H.Adj (z j) x → j = i ∨ i = j + 1 ∨ j = i + 1

variable [H.LocallyFinite] (geo : WheelGeometricDomain.Data ρ) (s : Fence H A B z)
  (r : Ribbon H A z) (u : Wide H A z 0)
include geo s r u

theorem pivot_of_narrow (n : ¬ Wide H A z 3) : ∃ v, Pivot H A z 3 v := by
  obtain ⟨v,a,b⟩ := r.bond 2
  have one {w} (k : w ∈ near H A (z 3)) : w = v :=
    Classical.byContradiction fun h => n ⟨w,k,v,b,h⟩
  obtain ⟨w,h,g⟩ := r.bond 3
  have eq := one h
  subst w
  have l : ¬ H.Adj (z 1) v := by
    intro e
    obtain ⟨x,m,_,d,_,k⟩ := diametric s geo 4 a.1 g.2 e
    exact span s geo u r m d k
  have d : ¬ H.Adj (z 5) v := by
    intro e
    obtain ⟨x,m,f,_,k,_⟩ := diametric s geo 5 a.1 e a.2
    exact span s geo u r m f k
  have o : ¬ H.Adj (z 0) v := by
    intro e
    have ne : z 1 ≠ v := fun h => (s.outside 1).1 (h.symm ▸ a.1)
    have far := short_chord s (i := 0) (j := 2) (by decide) (by decide)
    exact l ((geo.four_cycle_chord _ _ _ _ (s.rim 0) (s.rim 1) a.2 e.symm
      (s.dist.ne (by decide)) ne).resolve_left far)
  refine ⟨v,a.1,b.2,fun _ m e => one ⟨m,e⟩,a.2,g.2,?_⟩
  intro j e
  have all : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 5 ∨ j = 3 ∨ 3 = j + 1 ∨ j = 3 + 1 := by
    decide +kernel
  rcases all j with rfl|rfl|rfl|k
  · exact (o e).elim
  · exact (l e).elim
  · exact (d e).elim
  exact k

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
