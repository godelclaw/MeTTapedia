import MettapediaFourColor.StraightPoleContribution

/-!
# Between successive pentagonal runs there are at least three other faces
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

variable (cov : Covered G) (only : Only G v w) (ap : Apart G v w)
  (no : ¬Fan G v)
include geo cov only ap no

section
omit only ap
variable (wide : FanDistance G v 5) (far : Distant G v)
include wide far

theorem reach_two_wide (vp : G.Adj v p) (vy : G.Adj v y) (vq : G.Adj v q)
    (yp : G.Adj y p) (yq : G.Adj y q) (ne : p ≠ q)
    (dp : G.degree p = 5) (dq : G.degree q = 5) : False := by
  by_cases a : G.degree y = 5
  · exact no ⟨y,p,q,vy,vp,vq,yp,yq,ne,a,dp,dq⟩
  have b := far.low vy
  have d := geo.minimum_degree y
  exact one_gap_wide geo cov wide far vp vy vq yp yq ne dp (by omega) dq

theorem spaced_wide {n : ℕ} (u : Index n → W)
    (near : ∀ i, G.Adj v (u i)) (edge : ∀ i, G.Adj (u i) (u (i + 1)))
    (inj : Function.Injective u) :
    Spaced (fun i => G.degree (u i) = 5) := by
  have sep (i : Index n) : u i ≠ u (i + 2) := by
    intro e
    have d := steps (i + 1)
    rw [add_sub_cancel_right,show i + 1 + 1 = i + 2 by abel] at d
    exact d (inj e)
  have fwd (i : Index n) : G.Adj (u (i + 1)) (u (i + 2)) := by
    rw [show i + 2 = i + 1 + 1 by abel]
    exact edge _
  have skip (i : Index n) := reach_two_wide geo cov no wide far (near i) (near _) (near _)
    (edge i).symm (fwd i) (sep i)
  intro i d
  refine ⟨skip i d,?_⟩
  intro t
  have endEdge : G.Adj (u (i + 2)) (u (i + 3)) := by
    rw [show i + 3 = i + 2 + 1 by abel]
    exact edge _
  have step : i + 1 + 2 = i + 3 := by abel
  have a : G.degree (u (i + 1)) ≠ 5 := fun k => skip (i + 1) k (step.symm ▸ t)
  have b : G.degree (u (i + 2)) ≠ 5 := skip i d
  have lo (j) := far.low (near j)
  have six (j) (ne : G.degree (u j) ≠ 5) : G.degree (u j) = 6 := by
    have l := lo j
    have h := geo.minimum_degree (u j)
    omega
  exact two_gap_wide geo cov wide far (near i) (near _) (near _) (near _)
    (edge i).symm (fwd i) endEdge (sep i) (by rw [← step]; exact sep _)
    d (six _ a) (six _ b) t

end

theorem reach_two (vp : G.Adj v p) (vy : G.Adj v y) (vq : G.Adj v q)
    (yp : G.Adj y p) (yq : G.Adj y q) (ne : p ≠ q)
    (dp : G.degree p = 5) (dq : G.degree q = 5) : False :=
  reach_two_wide geo cov no only.wide (only.distant ap) vp vy vq yp yq ne dp dq

theorem spaced_rim {n : ℕ} (u : Index n → W)
    (near : ∀ i, G.Adj v (u i)) (edge : ∀ i, G.Adj (u i) (u (i + 1)))
    (inj : Function.Injective u) :
    Spaced (fun i => G.degree (u i) = 5) :=
  spaced_wide geo cov no only.wide (only.distant ap) u near edge inj

end
end FourColor.Augment.Local.Straight.Surround
