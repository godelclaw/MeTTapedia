import MettapediaFourColor.StraightPoleFacingFee

/-!
# A reserve at the edge of a cluster of large vertices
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

def trade (l y : ℕ) : ℤ :=
  (if l = 6 then 12 else 0) - (if y = 6 then 12 else 0) +
  (if l = 5 ∧ y = 7 then 4 else 0) - (if l = 7 ∧ y = 5 then 4 else 0)

def reserve (l y r : ℕ) : ℤ :=
  if y = 7 ∧ (l ≠ 7 ∨ r ≠ 7) then 1 else 0

def post (l y r : ℕ) : ℕ := if l = 5 ∧ y = 7 ∧ r = 5 then 1 else 0

theorem boundary_budget (p y q : Station) :
    let l := tier p
    let m := tier y
    let r := tier q
    readHigh l m r + 6 * (post l m r : ℤ) + reserve l m r ≤
      44 - 44 * ((if m = 7 then 1 else 0 : ℕ) : ℤ) + trade l m - trade m r := by
  cases p <;> cases y <;> cases q <;> decide +kernel

def saved (f : Index n → ℕ) := ∑ i, reserve (f i) (f (i+1)) (f (i+1+1))

theorem saved_nonneg (f : Index n → ℕ) : 0 ≤ saved f := by
  exact Finset.sum_nonneg fun _ _ => by unfold reserve; split <;> omega

theorem boundary_sum (g : Index n → Station) :
    let f := fun i => tier (g i)
    facing f + saved f ≤ 44 * ((n : ℤ) + 5) - 44 * (tops f : ℤ) := by
  let f := fun i => tier (g i)
  have shift (h : Index n → ℤ) : ∑ i, h (i+1) = ∑ i, h i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) h
  have b : ∑ i, (readHigh (f i) (f (i+1)) (f (i+1+1)) + 6 * (tips f i : ℤ) +
      reserve (f i) (f (i+1)) (f (i+1+1))) ≤
      ∑ i, (44 - 44 * ((if f (i+1) = 7 then 1 else 0 : ℕ) : ℤ) +
        trade (f i) (f (i+1)) - trade (f (i+1)) (f (i+1+1))) :=
    Finset.sum_le_sum fun i _ => boundary_budget (g i) (g (i+1)) (g (i+1+1))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at b
  rw [shift (fun i => trade (f i) (f (i+1))),
      shift (fun i => ((if f i = 7 then 1 else 0 : ℕ) : ℤ))] at b
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card (Index n) = n + 5 from Fintype.card_fin _,Nat.cast_add,Nat.cast_ofNat] at b
  change facing f + saved f ≤ 44 * ((n : ℤ) + 5) - 44 * (tops f : ℤ)
  unfold facing simpleHigh saved tops
  simp only [Nat.cast_sum]
  omega

theorem two_saved (f : Index 3 → ℕ) (two : tops f = 2) : 1 ≤ saved f := by
  by_contra! h
  have all (i : Index 3) (flag : f (i+1) = 7) : f i = 7 ∧ f (i+1+1) = 7 := by
    have le : reserve (f i) (f (i+1)) (f (i+1+1)) ≤ saved f :=
      Finset.single_le_sum (f := fun j => reserve (f j) (f (j+1)) (f (j+1+1)))
        (fun _ _ => by unfold reserve; split <;> omega) (Finset.mem_univ _)
    unfold reserve at le
    split at le <;> omega
  obtain ⟨j,hj⟩ : ∃ j, f j = 7 := by
    by_contra! out
    simp [tops,out] at two
  let i := j-1
  have hit : f (i+1) = 7 := by simpa [i] using hj
  obtain ⟨l,r⟩ := all i hit
  have ne : ∀ i : Index 3, i ≠ i+1 ∧ i ≠ i+1+1 ∧ i+1 ≠ i+1+1 := by decide +kernel
  have b := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k => if f k = 7 then 1 else (0 : ℕ))
    (Finset.subset_univ ({i,i+1,i+1+1} : Finset (Index 3))) (fun _ _ _ => Nat.zero_le _)
  rw [show (∑ k, if f k = 7 then 1 else 0) = (2:ℕ) from two,
    Finset.sum_insert (by simp [(ne i).1,(ne i).2.1]), Finset.sum_pair (ne i).2.2] at b
  simp [hit,l,r] at b

end Balance

end
end FourColor.Augment.Local.Straight.Surround
