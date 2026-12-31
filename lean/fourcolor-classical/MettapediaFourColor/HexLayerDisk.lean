import MettapediaFourColor.HexLayerSeven

/-!
# The exposed path cuts off a genuine disk
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexLayer
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation Region RimWord RingCut HexEar
variable {W : Type} {H : SimpleGraph W} {A B : Set W} {z y : Fin 6 → W} {v u : W}
  {ρ : Data H}

/-- The concealed side now includes the three old vertices. -/
def base (B : Set W) (z : Fin 6 → W) :=
  {v | v ∈ B ∨ ∃ i : Fin 6, i.val < 3 ∧ z i = v}

def front (A : Set W) (y : Fin 6 → W) :=
  {v | v ∈ A ∧ ∀ i : Fin 6, i.val < 4 → y i ≠ v}

variable (s : Strip H A B z y)
include s

theorem Strip.base_out (i : Fin 6) (n : 3 ≤ i.val) : z i ∉ base B z := by
  rintro (m|⟨j,h,e⟩)
  · exact (s.cut.outside i).2 m
  have := s.cut.dist e
  omega

theorem Strip.base_near (i) : y i ∉ base B z := by
  rintro (m|⟨j,_,e⟩)
  · exact Set.disjoint_left.mp s.cut.apart (s.inside _) m
  exact s.across _ _ e

theorem Strip.remainder : (front A y).Nonempty :=
  ⟨y 4,s.inside _,fun _ n h => (show ∀ i : Fin 6, i.val < 4 → i ≠ 4 by decide +kernel)
    _ n (s.dist h)⟩

theorem Strip.fence [H.LocallyFinite] (geo : WheelGeometricDomain.Data ρ)
    (r : Ribbon H A z) (wide : Wide H A z 1) (t : Three H A z) :
    Fence H (base B z) (front A y) (seven z y) := by
  refine ⟨s.inj,s.rim r t,s.chord geo r wide,by decide +kernel,by decide +kernel,
    ?_,?_,?_,?_⟩
  · intro i
    unfold seven
    split_ifs with h
    · exact ⟨s.base_near _,fun m => m.2 _ ((show ∀ i, tip i → (ix i).val < 4 by
        decide +kernel) i h) rfl⟩
    exact ⟨s.base_out _ ((show ∀ i, ¬ tip i → 3 ≤ (ix i).val by decide +kernel) i h),
      fun m => (s.cut.outside _).1 m.1⟩
  · intro v u m
    by_cases h : v ∈ A
    · have a : ∃ i : Fin 6, i.val < 4 ∧ y i = v := by
        by_contra n
        exact m ⟨h,fun i l e => n ⟨i,l,e⟩⟩
      obtain ⟨i,l,rfl⟩ := a
      obtain ⟨j,k,f⟩ := (show ∀ i : Fin 6, i.val < 4 → ∃ j, tip j ∧ ix j = i by
        decide +kernel) i l
      exact ⟨j,(ite_eq_left k).trans (congrArg y f)⟩
    obtain ⟨i,rfl⟩ := s.cut.all _ h (fun k => u (.inl k))
    have l : ¬ i.val < 3 := fun k => u (.inr ⟨i,k,rfl⟩)
    obtain ⟨j,k,f⟩ := (show ∀ i : Fin 6, ¬ i.val < 3 → ∃ j, ¬ tip j ∧ ix j = i by
      decide +kernel) i l
    exact ⟨j,(ite_eq_right k).trans (congrArg z f)⟩
  · rw [Set.disjoint_left]
    rintro v (h|⟨i,_,rfl⟩) m
    · exact Set.disjoint_left.mp s.cut.apart m.1 h
    exact (s.cut.outside _).1 m.1
  rintro u v (h|⟨i,k,rfl⟩) m a
  · exact s.cut.cut m.1 h a.symm
  rcases s.only (t i k) m.1 a with g|g
  · exact m.2 i (by omega) g.symm
  exact m.2 _ ((show ∀ i : Fin 6, i.val < 3 → (i + 1).val < 4 by decide +kernel)
    i k) g.symm

end
end FourColor.Augment.Local.Port.Dual.Moment.HexLayer
