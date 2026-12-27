import Mettapedia.Combinatorics.WitnessRigidity.BalanceTreeLower

/-!
# Linear measurements with arbitrary computation and branching between queries
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
open Finset JointTest FairCube
open scoped Classical

variable {I : Type*}

noncomputable section

variable [Fintype I] {w : Table I}
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {L : Table I →ₗ[ℝ] E}

/-- The disagreement frequencies are supplied at no cost and may enter
the control flow. Every query may depend on the complete record so far. -/
inductive Protocol (I : Type*) (E : Type*) [AddCommGroup E] [Module ℝ E] where
  | stop (result : Bool)
  | ask (probe : Table I →ₗ[ℝ] E) (next : E → Protocol I E)

namespace Protocol

def run (w : Table I) : Protocol I E → Bool
  | .stop b => b
  | .ask f k => run w (k (f w))

def length (w : Table I) : Protocol I E → ℕ
  | .stop _ => 0
  | .ask f k => 1 + length w (k (f w))

def trace (u : Table I) : Protocol I E → Submodule ℝ (Table I)
  | .stop _ => ⊤
  | .ask f k => LinearMap.ker f ⊓ trace u (k (f u))

omit [Fintype I] in
theorem follows (π : Protocol I E) (u w : Table I)
    (h : w - u ∈ trace u π) : run w π = run u π := by
  induction π with
  | stop => rfl
  | ask f k ih =>
    rw [trace] at h
    have he := LinearMap.mem_ker.mp h.1
    rw [map_sub,sub_eq_zero] at he
    rw [run,run,he]
    exact ih _ h.2

omit [Fintype I] in
theorem path (π : Protocol I E) (u : Table I) :
    ∃ (F : Type) (_ : Fintype F) (L : Table I →ₗ[ℝ] (F → E)),
      Fintype.card F = length u π ∧ ∀ w, L w = 0 → w ∈ trace u π := by
  induction π with
  | stop => exact ⟨Empty,inferInstance,0,by simp [length],fun _ _ => Submodule.mem_top⟩
  | ask f k ih =>
    obtain ⟨F,fi,L,hL,h⟩ := ih (f u)
    let M : Table I →ₗ[ℝ] (Option F → E) := LinearMap.pi (fun i => i.elim f (fun a =>
      (LinearMap.proj a).comp L))
    refine ⟨Option F,inferInstance,M,by simp [length,hL,add_comm],?_⟩
    intro w hw
    rw [trace]
    exact ⟨LinearMap.mem_ker.mpr (congrFun hw none),h w (funext fun a => congrFun hw (some a))⟩

theorem adaptive [Module.Finite ℝ E] (π : (Vec I → ℝ) → Protocol I E)
    (h : ∀ w, Positive w → total w = 1 → (run w (π (weights w)) = true ↔ Fair w)) :
    Fintype.card (Window I) * 2 ≤
      length (flat I) (π (weights (flat I))) * Module.finrank ℝ E := by
  obtain ⟨F,fi,L,hl,hh⟩ := path (π (weights (flat I))) (flat I)
  have he : Detects L := by
    intro w hp ht hw hL
    apply (h w hp ht).mp
    rw [hw,follows _ (flat I) w (hh _ (by rw [map_sub,hL,sub_self]))]
    exact (h _ (flat_pos I) (flat_total I)).mpr (flat_fair I)
  simpa only [Module.finrank_pi_fintype,sum_const,card_univ,smul_eq_mul,hl] using lower he

end Protocol

end

end Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
