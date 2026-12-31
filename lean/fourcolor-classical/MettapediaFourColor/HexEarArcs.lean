import MettapediaFourColor.HexEarWidth
import MettapediaFourColor.ShoreGrow

/-!
# Obtaining the pole model from two wide opposite sites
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

def stepSet (H : SimpleGraph W) (A : Set W) (z : Fin 6 → W) (i : Fin 6) :=
  near H A (z i) ∪ near H A (z (i + 1))

theorem pair_solid (r : Ribbon H A z) (i) : Solid H (stepSet H A z i) := by
  obtain ⟨_,u,v⟩ := r.bond i
  exact overlap (r.arc i) (r.arc (i + 1)) u v

theorem pair_sub (i) : stepSet H A z i ⊆ A := by
  rintro _ (h|h) <;> exact h.1

theorem pair_left (r : Ribbon H A z) (i j : Fin 6)
    (k : j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 1 + 1) :
    Touch H (z j) (stepSet H A z i) := by
  obtain ⟨x,u,v⟩ := r.bond i
  rcases k with rfl|rfl|rfl|rfl
  · obtain ⟨y,g,h⟩ := r.bond (i - 1)
    rw [sub_add_cancel] at h
    exact ⟨y,.inl h,g.2⟩
  · exact ⟨x,.inl u,u.2⟩
  · exact ⟨x,.inl u,v.2⟩
  · obtain ⟨y,g,h⟩ := r.bond (i + 1)
    exact ⟨y,.inr g,h.2⟩

variable [H.LocallyFinite] (geo : WheelGeometricDomain.Data ρ)
    (s : Fence H A B z) (r : Ribbon H A z)
    (u : Wide H A z 0) (v : Wide H A z 3)
include geo s r u v

theorem separate : Disjoint (stepSet H A z 1) (stepSet H A z 4) := by
  rw [Set.disjoint_left]
  rintro x (a|a) (b|b)
  · obtain ⟨t,tA,_,g,_,k⟩ := diametric s geo 1 a.1 a.2 b.2
    exact span s geo v r tA g k
  · exact span s geo u r a.1 b.2 a.2
  · exact span s geo v r a.1 a.2 b.2
  · obtain ⟨t,tA,g,_,k,_⟩ := diametric s geo 5 a.1 b.2 a.2
    exact span s geo u r tA g k

theorem obtainPoles [Finite W] (conn : H.Connected) :
    ∃ L R, Poles H A z L R := by
  obtain ⟨x,a,_⟩ := r.bond 1
  obtain ⟨y,b,_⟩ := r.bond 4
  obtain ⟨L,h,l,d,g,e⟩ := RingCut.grow (r.connected s conn) (pair_solid r 1)
    (pair_sub _) (pair_sub _) (separate geo s r u v)
    ⟨x,Or.inl a⟩ ⟨y,Or.inl b⟩
  refine ⟨L,stepSet H A z 4,⟨l,pair_sub _,d,g,pair_solid r 4,e,?_,?_⟩⟩
  · intro j k
    obtain ⟨w,a,b⟩ := pair_left r 1 j
      ((show ∀ j : Fin 6, j.val ≤ 3 → j = 1 - 1 ∨ j = 1 ∨ j = 1 + 1 ∨ j = 1 + 1 + 1 by
        decide +kernel) j k)
    exact ⟨_,h a,b⟩
  intro j k
  exact pair_left r 4 j
    ((show ∀ j : Fin 6, j = 0 ∨ 3 ≤ j.val →
      j = 4 - 1 ∨ j = 4 ∨ j = 4 + 1 ∨ j = 4 + 1 + 1 by decide +kernel) j k)

omit r in
theorem deep_of_wide [Finite W] (conn : H.Connected) (n : 3 ≤ A.ncard)
    (j : Fin 6) (m : RingCut.Site H A B (z j)) : Deep H A z := by
  have b := s.ribbon geo.cyclic geo.triangular m
  exact ⟨b.connected s conn,n,obtainPoles geo s b u v conn⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
