import MettapediaFourColor.EdgeTurnProduct

/-!
# Recovering the signs on a fan from its input word
-/
namespace FourColor.EdgeTurn
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarDualStructure EulerianSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SphericalTurns

def initialRun (b : ℕ → F2) (n : ℕ) := run ((List.range n).map b)

theorem initial (b : ℕ → F2) : initialRun b 0 = (0,0) := rfl

theorem advance (b : ℕ → F2) (n : ℕ) :
    initialRun b (n + 1) = ((initialRun b n).1 + b n,
      (initialRun b n).2 + sign (initialRun b n).1) := by
  simp only [initialRun,List.range_succ,List.map_append,List.map_singleton,snoc]

theorem contribution (b : ℕ → F2) (n : ℕ) :
    (initialRun b n).2 = ∑ i ∈ range n, sign (initialRun b i).1 := by
  induction n with
  | zero => simp [initial]
  | succ n ih => rw [advance,sum_range_succ]; simp [ih]

theorem jumps_of_prefix (b : ℕ → F2) (i : ℕ) :
    (initialRun b i).1 + (initialRun b (i + 1)).1 = b i := by
  rw [advance]
  exact (by decide : ∀ a b : F2, a + (a + b) = b) _ _

theorem read_prefix (b p : ℕ → F2) (n : ℕ)
    (step : ∀ i < n, p i + p (i + 1) = b i) (j : ℕ) (hj : j ≤ n) :
    (initialRun b j).1 = p 0 + p j := by
  induction j with
  | zero => exact (by decide : ∀ a : F2, 0 = a + a) _
  | succ j ih =>
    rw [advance,← step j hj]
    change (initialRun b j).1 + _ = _
    rw [ih (by omega)]
    exact (by decide : ∀ a b c : F2, a + b + (b + c) = a + c) _ _ _

theorem close_prefix (b p : ℕ → F2) (n : ℕ)
    (step : ∀ i < n, p i + p (i + 1) = b i)
    (back : p n = p 0) (zero : ∑ i ∈ range n, sign (p i) = 0) : initialRun b n = 0 := by
  apply Prod.ext
  · rw [read_prefix b p n step n le_rfl,back]
    exact (by decide : ∀ a : F2, a + a = 0) _
  · rw [contribution]
    refine Eq.trans (sum_congr rfl ?_) (show (∑ i ∈ range n, sign (p 0) * sign (p i)) = 0 by
      rw [← mul_sum,zero,mul_zero])
    intro i hi
    rw [read_prefix b p n step i (mem_range.mp hi).le,sign_add]

theorem closes (b : ℕ → F2) (n : ℕ) : initialRun b n = 0 ↔
    ∃ p : ℕ → F2, (∀ i < n, p i + p (i + 1) = b i) ∧ p n = p 0 ∧
      ∑ i ∈ range n, sign (p i) = 0 := by
  constructor
  · intro h
    exact ⟨fun i => (initialRun b i).1,fun i _ => jumps_of_prefix b i,
      congrArg Prod.fst h, (contribution b n).symm.trans (congrArg Prod.snd h)⟩
  rintro ⟨p,h,b',e⟩
  exact close_prefix b p n h b' e


end
end FourColor.EdgeTurn
