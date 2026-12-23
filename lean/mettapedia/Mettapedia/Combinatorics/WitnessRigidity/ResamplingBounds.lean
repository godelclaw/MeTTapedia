import Mettapedia.Combinatorics.WitnessRigidity.ResamplingConstraints

/-!
# The two stages of the comparison
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Resampling
open Finset Real Orbit

structure Bounds (β D N R U T L C : ℝ) : Prop where
  energy : 2*D ≤ N + R
  packing : T - U ≤ 2*N - R
  overlap : β * (2*U-D) ≤ 2*T-U
  fibre : U-T ≤ L
  joint : 5*U-R-2*T ≤ 2*C

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  {S : Finset X} {f : X → Y} {H : X → X → Y}

theorem bounds (h : Regular f H) (s : GroupSet S) {β : ℝ}
    (p : Growth f S β) (lo : 0 ≤ β) :
    Bounds β (log #S) (log #(S.image f)) (log (mass H S))
      (U h s) (T h s) (L h s) (commonSize h s) := by
  refine ⟨h.log_energy s, ?_, ?_, lower h s, shared_lower h s⟩
  · unfold T U
    rw [context_mean h s (fun x => log #((ker H S x).image f)),
      context_mean h s (fun x => log #(ker H S x)),← mul_sub]
    have pos := h.mass_pos s
    exact (inv_mul_le_iff₀ (by positivity)).mpr (h.upper s)
  · unfold U T
    rw [context_mean h s (fun x => log #((ker H S x).image f)),
      context_mean h s (fun x => log #(ker H S x))]
    have pos := h.mass_pos s
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < mass H S by positivity)
    rw [mul_left_comm _ β,mul_sub,mul_left_comm _ (2:ℝ),
      mul_inv_cancel_left₀ (by positivity),mul_sub (mass H S : ℝ),mul_left_comm (mass H S : ℝ) (2:ℝ),
      mul_inv_cancel_left₀ (by positivity),mul_inv_cancel_left₀ (by positivity)]
    exact h.second s p lo

/-- A rational approximation from below to the universal exponent. -/
def rate : ℝ := 585786 / 1000000

omit [DecidableEq X] in
theorem universal (h : Regular f H) (S : Finset X) : Growth f S rate := by
  intro V _ v
  apply le_trans _ (h.bound v)
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by exact_mod_cast v.pos))
  unfold rate
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem tradeoff {D N R u t l c d a b a' b' : ℝ}
    (i : Bounds rate D N R u t l c) (j : Profile rate u t l c d a b a' b')
    (pos : 0 ≤ D) :
    615*D - 371*(1000*N-585786/1000*D) ≤ 1000*d ∧
    29*D - 406*(1000*N-585786/1000*D) ≤ 1000*(d-u) := by
  rcases i with ⟨e,pack,ov,fib,pair⟩
  rcases j with ⟨lft,rgt,ins,out,g,tilt⟩
  unfold rate at *
  constructor <;> linarith

theorem rigidity (h : Regular f H) (s : GroupSet S) :
    615*log #S - 371*(1000*log #(S.image f) - 585786/1000*log #S)
      ≤ 1000*differenceSize h s ∧
    29*log #S - 406*(1000*log #(S.image f) - 585786/1000*log #S)
      ≤ 1000*(differenceSize h s - U h s) := by
  have p := universal h S
  obtain ⟨_,_,_,c⟩ := profile h s p (by norm_num [rate]) (by norm_num [rate])
  exact tradeoff (bounds h s p (by norm_num [rate])) c (log_nonneg (by exact_mod_cast s.pos))

end Mettapedia.Combinatorics.WitnessRigidity.Resampling
