import MettapediaFourColor.StraightPoleLowProceeds

/-!
# A second transfer around a large vertex
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Port.Wheel Parallel Ternary

variable {n : ℕ}


open Station

/-- Twice the signed receipt, with local redistribution. An adjacent
hexagon contributes five to a sole pentagon, three to any other
pentagon and one to a large position. -/
def shareFrom : Station → Station → ℤ
  | sixSite, soleFive => 5
  | sixSite, otherFive => 3
  | sixSite, topSite => 1
  | _, _ => 0

def bonus (l y : Station) := shareFrom l y - shareFrom y l

def nominal : Station → ℤ
  | soleFive => 0
  | otherFive => 5
  | _ => 10

def weight (y : Station) : ℤ := if tier y = 7 then 20 else 10

def adjusted (l y r : Station) : ℤ :=
  2 * rimNet topSite (tier l) y (tier r) + bonus l y - bonus y r + 2 * nominal y - weight y

def AdjacentHex (f : Index n → Station) :=
  ∀ i, f (i+1) = soleFive → f i = sixSite ∨ f (i+1+1) = sixSite

theorem adjust (l y r : Station) (flank : y = soleFive → l = sixSite ∨ r = sixSite) :
    0 ≤ adjusted l y r ∧
    (adjusted l y r = 0 →
      (y = sixSite → l = soleFive ∧ r = soleFive) ∧
      (y = soleFive → l = sixSite ∧ r = sixSite)) := by
  revert flank
  cases l <;> cases y <;> cases r <;> decide +kernel

theorem adjusted_total (f : Index n → Station) :
    (∑ i, adjusted (f i) (f (i+1)) (f (i+1+1))) =
      2 * payAround topSite f + 2 * (∑ i, nominal (f (i+1))) -
        ∑ i, weight (f (i+1)) := by
  have move (u : Index n → ℤ) : (∑ i, u (i + 1)) = ∑ i, u i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) u
  simp only [adjusted,payAround,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,move (fun i => bonus (f i) (f (i+1)))]
  ring

def Alternates (f : Index n → Station) :=
  ∀ i, f i = sixSite → f (i+1) = soleFive ∧ f (i+1+1) = sixSite

theorem adjusted_tight {f : Index n → Station} (ok : AdjacentHex f)
    (low : (∑ i, adjusted (f i) (f (i+1)) (f (i+1+1))) ≤ 0) :
    (∑ i, adjusted (f i) (f (i+1)) (f (i+1+1))) = 0 ∧ Alternates f := by
  let c i := adjusted (f i) (f (i+1)) (f (i+1+1))
  have pos (i) (_ : i ∈ Finset.univ) : 0 ≤ c i := (adjust _ _ _ (ok i)).1
  have eq (i) : c i = 0 :=
    le_antisymm ((Finset.single_le_sum pos (Finset.mem_univ _)).trans low) (pos i (Finset.mem_univ _))
  refine ⟨le_antisymm low (Finset.sum_nonneg pos),?_⟩
  intro i x
  have turn := ((adjust _ _ _ (ok (i-1))).2 (eq _)).1
  rw [sub_add_cancel] at turn
  have step := (turn x).2
  exact ⟨step,(((adjust _ _ _ (ok i)).2 (eq _)).2 step).2⟩

end
end FourColor.Augment.Local.Straight.Surround
