import MettapediaFourColor.StraightPoleLocalCover
import MettapediaFourColor.StraightPoleCentreRegions

/-!
# Single and repeated neighbourhoods with exceptions
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

namespace Balance
open Station
open scoped Classical
variable {n : ℕ}

open Selection Centre
open Fin.NatCast

theorem single_row (b : ℕ) (small : b < 1056) (p : Affordable G (LargeFaces G) b) :
    MixedCover G := by
  refine ⟨1,1,by decide,fun _ => LargeFaces G,fun _ => b,by simpa using small,fun _ => p,?_⟩
  intro x m
  simp [m]

theorem one_centre (a : W) {b : ℕ} (size : b < 592) (p : Affordable G (Centre.remote G a) b) :
    MixedCover G := by
  let s := (LargeFaces G).filter fun x => a = x ∨ G.Adj a x
  have good : Affordable G s 464 :=
    .inr (.inr ⟨le_rfl,a,fun x m => (Finset.mem_filter.mp m).2⟩)
  refine ⟨1,2,by decide,![s,Centre.remote G a],![464,b],?_,?_,?_⟩
  · rw [Fin.sum_univ_two]
    change 464 + b < 1056 * 1
    omega
  · intro i
    fin_cases i
    · exact good
    exact p
  intro x m
  apply Finset.card_pos.mpr
  by_cases hit : a = x ∨ G.Adj a x
  · exact ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨m,hit⟩⟩⟩
  have out : x ∈ Centre.remote G a :=
    Finset.mem_filter.mpr ⟨m,fun e => hit (.inl e.symm),fun e => hit (.inr e)⟩
  exact ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,out⟩⟩

theorem remote_five (a : W) (small : (Centre.remote G a).card ≤ 5) : MixedCover G :=
  one_centre a (b := 580) (by decide) (.inl (by omega))

theorem remote_two (a : W) (small : ∀ t ⊆ Centre.remote G a, Separate G t → t.card ≤ 2) :
    MixedCover G :=
  one_centre a (b := 522) (by decide) (.inr (.inl fun t m h => by have := small t m h; omega))

theorem repeated {n k : ℕ} (p : 0 < n) (cheap : 29*k < 66*n) (s : Fin k → Finset W)
    (good : ∀ i, Centre.Region G (s i))
    (cover : ∀ x ∈ LargeFaces G, n ≤ (Finset.univ.filter fun i => x ∈ s i).card) :
    MixedCover G := by
  refine ⟨n,k,p,s,fun _ => 464,?_,?_,cover⟩
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  intro i
  rcases good i with few|star
  · exact .inl (by change 116 * (s i).card ≤ 464; omega)
  exact .inr (.inr ⟨le_rfl,star⟩)

end Balance

end
end FourColor.Augment.Local.Straight.Surround
