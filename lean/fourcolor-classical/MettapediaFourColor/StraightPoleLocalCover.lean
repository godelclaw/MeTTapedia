import MettapediaFourColor.StraightPoleSiteCredit

/-!
# Bound the cost on any part of the large vertices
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
def ThinCost (G : SimpleGraph W) (s : Finset W) (b : ℕ) :=
  ∀ t ⊆ s, Separate G t → 261 * t.card ≤ b

/-- Each row may use the cheapest of three arguments. -/
def Affordable (G : SimpleGraph W) (s : Finset W) (b : ℕ) :=
  116 * s.card ≤ b ∨ ThinCost G s b ∨
    (464 ≤ b ∧ ∃ a : W, ∀ x ∈ s, a = x ∨ G.Adj a x)

def MixedCover (G : SimpleGraph W) [G.LocallyFinite] :=
  ∃ n k : ℕ, 0 < n ∧ ∃ s : Fin k → Finset W, ∃ b : Fin k → ℕ,
    (∑ i, b i) < 1056 * n ∧ (∀ i, Affordable G (s i) (b i)) ∧ ∀ x ∈ LargeFaces G,
      n ≤ (Finset.univ.filter (fun i => x ∈ s i)).card

variable (h : Guards R) (noTurn : ¬SoleTurn G) (quiet : QuietWings G)
include geo h noTurn quiet

theorem subset_credit {s : Finset W} (sub : s ⊆ sparseLarge G) :
    Credit G s (credit G) (largeDegree G) := by
  have cap := credit_prices geo h noTurn quiet
  refine ⟨?_,fun x m => cap.full x (sub m),fun x m => cap.shared x (sub m),?_,
    fun x m => cap.triple x (sub m),fun x m => cap.four x (sub m),
    fun x m => cap.small x (sub m)⟩
  · intro x m
    apply le_trans _ (cap.degree x (sub m))
    exact Finset.card_le_card (Finset.filter_subset_filter _ sub)
  intro x m num corner
  apply cap.corner x (sub m) num
  obtain ⟨y,hy,z,hz,e⟩ := corner
  have pull : links G s x ⊆ links G (sparseLarge G) x := Finset.filter_subset_filter _ sub
  exact ⟨y,pull hy,z,pull hz,e⟩

theorem thin_cost {s : Finset W} {b : ℕ} (limit : ThinCost G s b) :
    ∑ y ∈ s, part G y ≤ (b : ℤ) := by
  let t := s ∩ sparseLarge G
  have sub : t ⊆ sparseLarge G := Finset.inter_subset_right
  have good := subset_credit geo h noTurn quiet sub
  obtain ⟨I,opt⟩ := select G t (credit G)
  have allow := limit I (opt.subset.trans Finset.inter_subset_left) opt.free
  have sum := Finset.sum_le_sum (s := I) fun x hx =>
    charge_discount good (thin_links geo t) opt hx
  rw [Finset.sum_const,smul_eq_mul] at sum
  have full := opt.total
  have cmp : ∑ x ∈ t, credit G x ≤ b := by omega
  have restrict : ∑ y ∈ t, part G y = ∑ y ∈ s, part G y := by
    refine Finset.sum_subset Finset.inter_subset_left ?_
    intro x m out
    by_cases high : 7 ≤ G.degree x
    case neg => simp [part,mass,high]
    have big : 5 ≤ largeDegree G x := by
      by_contra! no
      exact out (Finset.mem_inter.mpr ⟨m,Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,high⟩,by omega⟩⟩)
    rw [part_eq high,(credit_links geo h noTurn quiet
      (Finset.Subset.refl (LargeFaces G)) high).2.2.2.2 big,Nat.cast_zero]
  rw [← restrict]
  have eq : ∑ x ∈ t, part G x = ((∑ x ∈ t, credit G x : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun x m =>
      part_eq (Finset.mem_filter.mp (Finset.mem_filter.mp (sub m)).1).2
  rw [eq]
  exact_mod_cast cmp

end Balance

end
end FourColor.Augment.Local.Straight.Surround
