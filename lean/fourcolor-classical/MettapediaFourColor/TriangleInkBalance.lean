import MettapediaFourColor.TriangleInkPhase

/-!
# Adding up local quantities by edge and by triangle
-/
namespace FourColor.TriangleInk
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarDualStructure EulerianSphere
open SphericalTurns EdgeTurn GoertzelV24FaceDualConnectedness
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (geo : Geometry R)

theorem edge_sum {A : Type} [AddCommMonoid A] (p : R.D → A) (q : E → A)
    (pair : ∀ d, p d + p (R.alpha d) = q (R.edgeOf d)) :
    ∑ d, p d = ∑ e, q e := by
  rw [← sum_fiberwise univ R.edgeOf p]
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨d,hd⟩ := R.dartsOn_nonempty e
  have eq := R.mem_dartsOn.mp hd
  have two : univ.filter (fun a => R.edgeOf a = e) = {d,R.alpha d} := by
    ext a
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · exact fun h => R.edge_fiber_two_cases eq h
    · rintro (rfl|rfl)
      · exact eq
      · rwa [R.edge_alpha]
  have ne : d ≠ R.alpha d := fun h => R.no_self_loops d (congrArg R.vertOf h)
  rw [two,sum_insert (notMem_singleton.mpr ne),sum_singleton,pair,eq]

theorem triangle_sum {A : Type} [AddCommMonoid A] (p : R.D → A) (q : R.D → A)
    (cell : ∀ d, p d + p (R.phi d) + p (R.phi (R.phi d)) = q d) :
    (∑ d, p d) + (∑ d, p d) + ∑ d, p d = ∑ d, q d := by
  simp_rw [← cell]
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp R.phi (fun d => p (R.phi d)),
    Equiv.sum_comp R.phi p]

def unitAt (a : K) : ℕ := if a = 1 then 1 else 0

def pos (a : K) (m : Bool) : ℕ := unitAt a + count m

theorem one_position : ∀ a b c i j k, Cell a b c i j k →
    pos a i + pos b j + pos c k = 1 := by decide +kernel

theorem balance {x m} (h : Marked R x m) :
    Fintype.card R.D = 6 * ((∑ e, unitAt (x e)) + ∑ e, count (m e)) := by
  let p (d : R.D) := pos (x (R.edgeOf d)) (m (R.edgeOf d))
  have triple := triangle_sum R p (fun _ => 1) (fun d => one_position _ _ _ _ _ _ (h d))
  have pair := edge_sum R p (fun e => pos (x e) (m e) + pos (x e) (m e))
    (by intro d; simp only [p,R.edge_alpha])
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at triple
  unfold pos at pair
  simp only [sum_add_distrib] at pair
  omega

end
end FourColor.TriangleInk
