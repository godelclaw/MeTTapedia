import Mettapedia.Combinatorics.WitnessRigidity.JetWide

/-!
# Accounting for an arbitrary block by a polynomial

A zero of order a can cover fibres of size up to 3^a. Only the
block size and the degree of the accounting polynomial enter the
bound. Even nonlinear blocks are allowed.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Jet
open Finset MvPolynomial
open scoped Classical

variable {n k : ℕ} {Y Z : Type*}

def Covers (g : Point (n+k) → Z) (r : Test n) : Prop :=
  ∀ x : Point n, ∀ z, ∀ d, (shift x r).coeff d ≠ 0 →
    (#(univ.filter fun t : Point k => g (join x t) = z) : ℚ) *
      pay (Finsupp.degree d) ≤ 1

theorem weighted_fibres {I : Type*} [Fintype I] (v : I → Z) {w : Z → ℚ}
    (b : ∀ z, 0 ≤ w z) {a : ℚ}
    (c : ∀ z, (#(univ.filter fun i => v i = z) : ℚ) * a ≤ 1) :
    (∑ i, w (v i)) * a ≤ ∑ z ∈ univ.image v, w z := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image v)
    (g := v) (fun i j => mem_image_of_mem v j),sum_mul]
  refine sum_le_sum fun z _ => ?_
  have e : ∑ i ∈ univ.filter (fun i => v i = z), w (v i) =
      ∑ _i ∈ univ.filter (fun i => v i = z), w z :=
    sum_congr rfl fun i h => congrArg w (mem_filter.mp h).2
  rw [e,sum_const,nsmul_eq_mul,mul_comm _ (w z),mul_assoc]
  exact mul_le_of_le_one_right (b z) (c z)

theorem Wide.batch {f : Point n → Y} (h : Wide f)
    (g : Point (n+k) → Z) (read : Z → Y)
    (old : ∀ (x : Point n) (t : Point k), read (g (join x t)) = f x)
    {r : Test n} (nz : r ≠ 0) (deg : r.totalDegree ≤ k) (c : Covers g r) :
    Wide g := by
  apply h.refine g read
  intro p a w b t
  obtain ⟨q,s,v,l,u⟩ := block a
  have pos : 0 < (3 : ℚ)^k * rate s := mul_pos (by positivity) (rate_pos _)
  refine ⟨q*r,3^k * rate s, mul_ne_zero v nz,pos,?_,?_⟩
  · have j := totalDegree_mul q r
    have e : (q*r).totalDegree + s ≤ p.totalDegree + k := by omega
    have y := rate_anti e
    rw [rate_add,rate_add] at y
    have i := mul_le_mul_of_nonneg_right y (show 0 ≤ (3:ℚ)^k by positivity)
    have m : rate k * 3^k = 2^k := by unfold rate; rw [← mul_pow]; norm_num
    calc 2^k * rate p.totalDegree = rate p.totalDegree * (rate k * 3^k) := by
            rw [m,mul_comm]
         _ ≤ _ := by linarith
  intro x d e
  obtain ⟨i,j,rfl,ci,cj⟩ := term_mul e
  have u' := (le_div_iff₀ pos).mp (u _ t x i ci)
  rw [map_add,pay_add]
  apply (le_div_iff₀ pos).mpr
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right u' (pay_pos _).le).trans
    ((weighted_fibres (g ∘ join x) b (fun z => c x z j cj)).trans
      (subpart g read b (f x) (join x) (old x)))

end Mettapedia.Combinatorics.WitnessRigidity.Jet
