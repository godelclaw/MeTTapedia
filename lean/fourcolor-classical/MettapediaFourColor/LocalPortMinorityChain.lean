import MettapediaFourColor.LocalPortMinorityExpansion

/-!
# Positivity on consecutive groups of diameters

If the equal end colours allow a split to slide, each additional
split counts a shared measurement. The value on a run of r ties
is the sum of its r joint measurements less the r−1 internal
ordinary measurements. Going all the way around uses five of each.
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Fifths
open Board

def exampleWord (j : Fin 4) (k : Id) : Rim :=
  let v : Fin 4 → Fin 10 → Fin 4 :=
    ![![0,1,0,2,3,0,1,2,3,1], ![0,1,0,2,3,0,1,0,3,2],
      ![0,1,2,3,1,0,1,2,3,2], ![0,1,0,2,3,0,1,0,2,3]]
  fun i => letter (v j (i - start k))

def run (k : Id) : ℕ → Id → ℤ
  | 0, _ => 0
  | n+1, i => (if i = k then 1 else 0) + run (k+1) n i

theorem examples : ∀ (j : Fin 4) (k i : Id),
    model false i (exampleWord j k) = run k (min (j.val+3) 5) i ∧
    model true i (exampleWord j k) = run k (j.val+2) i := by
  decide +kernel

theorem read_examples {N : Rim → ℤ} (h : N = join (primary N) (correction N))
    (j : Fin 4) (k : Id) :
    N (exampleWord j k) = (∑ i, primary N i * run k (min (j.val+3) 5) i) +
      (∑ i, correction N i * run k (j.val+2) i) := by
  have eq := congrFun h (exampleWord j k)
  simpa only [join,fun i => (examples j k i).1,fun i => (examples j k i).2,
    Finset.sum_add_distrib] using eq

theorem run_next (k : Id) (f : Id → ℤ) (n : ℕ) :
    (∑ i, f i * run k (n+1) i) = f k + ∑ i, f i * run (k+1) n i := by
  simp [run,mul_add,Finset.sum_add_distrib,mul_ite]

private theorem run_zero (i k : Id) : run i 0 k = 0 := rfl

structure Enough (a b : Id → ℤ) : Prop where
  first : ∀ i, 0 ≤ a i
  second : ∀ i, 0 ≤ b i
  two : ∀ i, a (i+1) ≤ b i + b (i+1)
  three : ∀ i, a (i+1) + a (i+2) ≤ b i + b (i+1) + b (i+2)
  four : ∀ i, a (i+1) + a (i+2) + a (i+3) ≤ b i + b (i+1) + b (i+2) + b (i+3)
  cycle : ∀ i, a i + a (i+1) + a (i+2) + a (i+3) + a (i+4) ≤
    b i + b (i+1) + b (i+2) + b (i+3) + b (i+4)

private theorem num (i : Id) : i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i + 3 ∧
    i + 3 + 1 = i + 4 ∧ i + 4 + 1 = i := by decide +revert +kernel

theorem enough {N : Rim → ℤ} (h : N = join (primary N) (correction N))
    (pos : ∀ w, 0 ≤ N w) : Enough (primary N) (joint N) := by
  have test (j : Fin 4) (i : Id) := (pos _).trans_eq (read_examples h j i)
  refine ⟨fun _ => pos _,fun _ => pos _,?_,?_,?_,?_⟩
  all_goals intro i
  · have eq := test 0 i
    change 0 ≤ (∑ k, primary N k * run i 3 k) + (∑ k, correction N k * run i 2 k) at eq
    simp only [run_next,run_zero,mul_zero,Finset.sum_const_zero,correction,(num i).1] at eq
    omega
  · have eq := test 1 i
    change 0 ≤ (∑ k, primary N k * run i 4 k) + (∑ k, correction N k * run i 3 k) at eq
    simp only [run_next,run_zero,mul_zero,Finset.sum_const_zero,correction,(num i).1,
      (num i).2.1] at eq
    omega
  · have eq := test 2 i
    change 0 ≤ (∑ k, primary N k * run i 5 k) + (∑ k, correction N k * run i 4 k) at eq
    simp only [run_next,run_zero,mul_zero,Finset.sum_const_zero,correction,(num i).1,
      (num i).2.1,(num i).2.2.1] at eq
    omega
  have eq := test 3 i
  change 0 ≤ (∑ k, primary N k * run i 5 k) + (∑ k, correction N k * run i 5 k) at eq
  simp only [run_next,run_zero,mul_zero,Finset.sum_const_zero,correction,(num i).1,
    (num i).2.1,(num i).2.2.1,(num i).2.2.2] at eq
  omega

end Fifths

end
end FourColor.Augment.Local.Port.Dual.Minority
