import MettapediaFourColor.StraightPoleNeighbourCredit

/-!
# One covering inequality across all three kinds of set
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

open Selection EndCount
open Centre (meets)
variable (h : Guards R) (noTurn : ¬SoleTurn G) (quiet : QuietWings G)
include geo h noTurn quiet

theorem choose_row {s : Finset W} {b : ℕ} (allowed : Affordable G s b) :
    ∃ r : Option W, (∀ x ∈ s, meets G s r x) ∧
      ∑ y, entry G (mass G) s r y ≤ (b : ℤ) := by
  rcases allowed with size|thin|⟨enough,a,near⟩
  · refine ⟨none, fun x m => m,?_⟩
    rw [plain_entry]
    exact (site_sum geo h noTurn quiet s).trans (by exact_mod_cast size)
  · refine ⟨none, fun x m => m,?_⟩
    rw [plain_entry]
    exact thin_cost geo h noTurn quiet thin
  refine ⟨some a,near,?_⟩
  rw [centre_entry]
  exact (neighbourhood_cap geo h noTurn quiet a).trans (by exact_mod_cast enough)

theorem no_cover : ¬ MixedCover G := by
  rintro ⟨n,k,pos,s,b,small,good,cover⟩
  choose r incl price using fun i => choose_row geo h noTurn quiet (good i)
  have support (x : W) (p : 0 < mass G x) : x ∈ LargeFaces G := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    unfold mass at p
    split at p
    · assumption
    omega
  have above := mul_le_mul_of_nonneg_left (mass_total geo h quiet)
    (show (0 : ℤ) ≤ n by omega)
  have cmp := above.trans (cover_sum n (mass G) support s r b cover incl price)
  omega

end Balance

end
end FourColor.Augment.Local.Straight.Surround
