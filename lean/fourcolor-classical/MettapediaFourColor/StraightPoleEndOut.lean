import MettapediaFourColor.StraightPoleEndReach

/-!
# How an active pentagon shares its loss with its neighbours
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

namespace EndCount
open scoped Classical
def Branch (G : SimpleGraph W) [G.LocallyFinite] (p : W) := 3 ≤ (atFives G p).card

def Heavy (G : SimpleGraph W) [G.LocallyFinite] (p : W) := p ∈ low G ∧ 1 < loss G p

def billTo (G : SimpleGraph W) [G.LocallyFinite] (p x : W) : ℕ :=
  if Heavy G p ∧ G.Adj p x then
    if Continues G x then (if Branch G p then 1 else 0) else 3
  else 0

def outlay (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∑ x ∈ Fives G, billTo G p x

def owing (G : SimpleGraph W) [G.LocallyFinite] (x : W) :=
  ∑ p ∈ Fives G, billTo G p x

include geo in
theorem leaf (h : Guards R) (blocked : ¬SmallMove geo)
    (rule : Closes G) (heavy : Heavy G p) : ∃ x ∈ atFives G p, ¬Continues G x := by
  obtain ⟨cp,quiet⟩ := mem_low.mp heavy.1
  by_cases many : 3 ≤ (atFives G p).card
  · obtain ⟨x,m,e⟩ := (branch_leaf geo h blocked p cp.1 many).2.resolve_left quiet
    refine ⟨x,m,fun cx => ?_⟩
    have := cx.2
    rw [e,Finset.card_singleton] at this
    omega
  by_contra! no
  obtain ⟨x,y,hx,hy,ne⟩ := Finset.one_lt_card_iff.mp cp.2
  have corner : Corner G p :=
    ⟨x,hx,y,hy,rule _ cp.1 quiet _ _ (mem_atFives.mp hx).1 (mem_atFives.mp hy).1
      (no x hx) (no y hy) ne⟩
  exact Nat.not_lt_of_ge (((short geo cp.1).2.2 (by omega)).2 corner) heavy.2

include geo in
theorem bill_sent (h : Guards R) (blocked : ¬SmallMove geo)
    (rule : Closes G) (heavy : Heavy G p) : 2 * loss G p ≤ 3 + outlay G p := by
  obtain ⟨x,hx,leafX⟩ := leaf geo h blocked rule heavy
  have cp := (mem_low.mp heavy.1).1
  have sub : atFives G p ⊆ Fives G := fun _ hy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_atFives.mp hy).2⟩
  have most : ∑ y ∈ atFives G p, billTo G p y ≤ outlay G p :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have pay : billTo G p x = 3 := by simp [billTo,heavy,(mem_atFives.mp hx).1,leafX]
  rw [← Finset.sum_erase_add _ _ hx,pay] at most
  by_cases many : Branch G p
  · have one (y) (hy : y ∈ (atFives G p).erase x) : 1 ≤ billTo G p y := by
      have py := (mem_atFives.mp (Finset.mem_of_mem_erase hy)).1
      simp only [billTo,heavy,py,true_and,↓reduceIte,many]
      split <;> decide
    have all := Finset.sum_le_sum one
    rw [Finset.sum_const,smul_eq_mul,mul_one] at all
    have := Finset.card_erase_add_one hx
    unfold Branch at many
    have : loss G p ≤ 4 := Nat.sub_le _ _
    omega
  unfold Branch at many
  have := ((short geo cp.1).2.2 (by omega)).1
  omega


end EndCount

end
end FourColor.Augment.Local.Straight.Surround
