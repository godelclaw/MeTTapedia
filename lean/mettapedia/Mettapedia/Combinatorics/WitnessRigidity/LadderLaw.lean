import Mettapedia.Combinatorics.WitnessRigidity.LadderGraph

/-!
# Exact exponential reuse despite every principal comparison
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Ladder
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


theorem full_thresholds : Thresholds requests offers :=
  (half_thresholds.product half_thresholds).recode (Equiv.refl Source) (Equiv.prodComm _ _)
    (OrderIso.refl Level) (fun _ => rfl) (fun _ => rfl)

theorem full_price : ExactFactor requests offers (7473^2) (7168^2) := by
  rw [sq,sq]
  exact (half_exact.product half_exact).recode (Equiv.refl Source) (Equiv.prodComm _ _)
    (OrderIso.refl Level) (fun _ => rfl) (fun _ => rfl)

def Serves (n k : ℕ) :=
  ∃ f : (Fin n → Source) → ((Fin n → Source) × Fin k), Function.Injective f ∧
    ∀ x t i j, edge i j → lit (x t) i → ¬ lit ((f x).1 t) j

theorem serves_iff (n k : ℕ) :
    Serves n k ↔ Routes (repeatMap n requests) (repeatMap n offers) (fun _ => k) := by
  constructor
  · rintro ⟨f,hf,h⟩
    refine ⟨fun x => ⟨(f x).1,(f x).2⟩,?_,fun x t => (bipartite _ _).mpr (h x t)⟩
    intro x y he
    exact hf (congrArg (fun w : Σ _ : Fin n → Source, Fin k => (w.1,w.2)) he)
  rintro ⟨f,hf,h⟩
  refine ⟨fun x => ((f x).1,(f x).2),?_,fun x t => (bipartite _ _).mp (h x t)⟩
  intro x y he
  exact hf (congrArg (fun w : (Fin n → Source) × Fin k =>
    (⟨w.1,w.2⟩ : Σ _ : Fin n → Source, Fin k)) he)

/-- All $2^{8n}$ single-threshold tests pass, yet serving the requests
together incurs exponential reuse, even with arbitrary joint choices. -/
theorem law (n : ℕ) :
    Thresholds (repeatMap n requests) (repeatMap n offers) ∧
    ∀ k, Serves n k ↔ 7473^(2*n) ≤ k*7168^(2*n) := by
  refine ⟨full_thresholds.power n,fun k => ?_⟩
  rw [serves_iff,(full_price.power n).integral,pow_mul,pow_mul]

theorem no_permutation {n : ℕ} (hn : 0 < n) :
    ¬ ∃ σ : Equiv.Perm (Fin n → Source), ∀ x t i j, edge i j → lit (x t) i → ¬lit (σ x t) j := by
  rintro ⟨σ,hσ⟩
  have he : Serves n 1 :=
    ⟨fun x => (σ x,0), fun _ _ h => σ.injective (Prod.mk.inj h).1,hσ⟩
  have hl := ((law n).2 1).mp he
  rw [one_mul] at hl
  exact (Nat.pow_lt_pow_left (by decide : 7168 < 7473) (by omega : 2*n ≠ 0)).not_ge hl

end

end Mettapedia.Combinatorics.WitnessRigidity.Ladder
