import Mettapedia.Combinatorics.WitnessRigidity.NibbleRound

/-!
# A finite propagation theorem for joint survival of small sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable [Fintype E] [Fintype X]


def advance (H : E → Finset V) (F : X → Finset V) (x : X × (E → Bool)) :=
  rest H (F x.1) x.2

def step (E : Type) [Fintype E] (D ε : ℝ) (μ : X → ℝ) :=
  tensor μ (marks E (chance D ε))

theorem step_law (E : Type) [Fintype E] (hm : CrossMass.Distribution μ)
    (hd : 0 < D) (hp : 0 ≤ ε) : CrossMass.Distribution (step E D ε μ) :=
  tensor_law hm (marks_law E (chance_nn hd hp) (chance_one _ _))

theorem Accurate.advance (r : Accurate μ F k h ρ) (g : Regular H k D δ) (hp : 0 ≤ ε) :
    Accurate (step E D ε μ) (advance H F) k (h*decay k ε h) (ρ + ε*loss k δ ρ) := by
  obtain ⟨hl,hu⟩ := decay_mem k hp r.lo
  have hn := g.nn
  have hr := r.nn
  refine ⟨step_law E r.dist g.pos hp,mul_nonneg r.lo hl,mul_le_one₀ r.hi hl hu,
    by unfold loss; positivity,fun S hs => ?_⟩
  rw [survive,step,tensor_mean]
  simp only [Nibble.advance,exact_forecast]
  exact r.propagate g hp hs

def target (k : ℕ) (ε : ℝ) : ℕ → ℝ
  | 0 => 1
  | t+1 => target k ε t * decay k ε (target k ε t)

def error (k : ℕ) (ε δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => error k ε δ t + ε * loss k δ (error k ε δ t)

omit [Fintype E] [Fintype X] in
theorem error_zero (k t : ℕ) (ε : ℝ) : error k ε 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [error,ih,loss]

omit [Fintype E] [Fintype X] in
theorem error_continuous (k t : ℕ) (ε : ℝ) :
    Continuous (fun δ => error k ε δ t) := by
  induction t with
  | zero => exact continuous_const
  | succ t ih =>
    simp only [error,loss]
    fun_prop

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
