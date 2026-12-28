import MettapediaFourColor.StraightPoleCentreRegionsRemaining

/-!
# Multiplicity in covers by closed neighbourhoods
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

namespace Centre
/-- Rational covers of total weight at most two, with a common denominator.
Rows may repeat. -/
def Fractional (G : SimpleGraph W) [G.LocallyFinite] :=
  ∃ n k : ℕ, 0 < n ∧ k ≤ 2 * n ∧ ∃ s : Fin k → Finset W,
    (∀ i, Region G (s i)) ∧ ∀ x ∈ LargeFaces G,
      n ≤ (Finset.univ.filter (fun i => x ∈ s i)).card

variable {I : Type} [Fintype I]

/- At most n identical neighbourhoods are needed to supply n hits.
Unlabelled rows need not agree. -/
omit [Fintype W] in
theorem trim (n : ℕ) (rows : I → Option W) (marked : Finset W)
    (hits : I → W → Prop)
    (same : ∀ i j x, rows i = some x → rows j = some x → ∀ y, hits i y → hits j y)
    (all : ∀ x ∈ marked, n ≤ (Finset.univ.filter fun i => hits i x).card) :
    ∃ t : Finset I, (∀ x ∈ marked, n ≤ (t.filter fun i => hits i x).card) ∧
      ∀ x, (t.filter fun i => rows i = some x).card ≤ n := by
  classical
  let full (t : Finset I) := ∀ x ∈ marked, n ≤ (t.filter fun i => hits i x).card
  let ts := Finset.univ.powerset.filter full
  have start : Finset.univ ∈ ts := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),all⟩
  obtain ⟨t,m,least⟩ := Finset.exists_min_image ts Finset.card ⟨_,start⟩
  have ok := (Finset.mem_filter.mp m).2
  refine ⟨t,ok,fun x => ?_⟩
  by_contra! extra
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) extra)
  obtain ⟨mem,row⟩ := Finset.mem_filter.mp hi
  refine (Finset.card_erase_lt_of_mem mem).not_ge (least _
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),?_⟩))
  intro y my
  by_cases hit : hits i y
  · have sub : (t.filter fun j => rows j = some x).erase i ⊆
        (t.erase i).filter (fun j => hits j y) := by
      intro j mj
      obtain ⟨diff,mj⟩ := Finset.mem_erase.mp mj
      obtain ⟨mj,rj⟩ := Finset.mem_filter.mp mj
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨diff,mj⟩,same i j x row rj y hit⟩
    refine le_trans ?_ (Finset.card_le_card sub)
    rw [Finset.card_erase_of_mem hi]
    omega
  refine (ok y my).trans (Finset.card_le_card ?_)
  intro j mj
  obtain ⟨mj,hj⟩ := Finset.mem_filter.mp mj
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun e => hit (e ▸ hj),mj⟩,hj⟩

end Centre

end
end FourColor.Augment.Local.Straight.Surround
