import Mettapedia.QuantumTheory.YangMills.CenteredStarBasis

/-!
# Quaternion arithmetic of the two layers of a star

Each modified outer link takes a unit step in the oriented plane
of its two arm values. Compute the three Wilson face prices and
the straight crossing corrections for both connector orders.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion RealInnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths.Lift

open CenteredConnectors CenteredWords
open WilsonPathDispersion (Letter)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates

open SU2WilsonBlockIntegration (potential)
open SU2WilsonAveragedClassical (pairing_quaternion)
open SU2WilsonAveragedLinearization (quaternion_inv_star)

def c : ℝ := 99/101
def d : ℝ := 20/101

theorem circle : c^2 + d^2 = 1 := by norm_num [c,d]

def bend (x y : ℍ) := c • x + d • y

theorem bend_unit {x y : SU2} (h : ⟪quaternion x,quaternion y⟫ = 0) :
    ‖bend (quaternion x) (quaternion y)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [bend,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,h,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,norm_quaternion,norm_quaternion]
  norm_num [c,d]

/-- Link from the tip labelled by x to the site shared with y. -/
def arm (x y : SU2) : SU2 :=
  if h : ⟪quaternion x,quaternion y⟫ = 0 then
    x⁻¹ * groupPoint _ (bend_unit h)
  else 1

variable {x y z : SU2}

theorem outbound (h : ⟪quaternion x,quaternion y⟫ = 0) :
    quaternion (x * arm x y) = bend (quaternion x) (quaternion y) := by
  rw [arm,dite_eq_left h,mul_inv_cancel_left,to_quaternion]

theorem potential_pair (u v : SU2) :
    potential (u*v⁻¹) = 1 - ⟪quaternion u,quaternion v⟫ := by
  rw [real_inner_comm]
  change _ = 1 - SU2WilsonAveragedKernel.pairing v (quaternion u)
  rw [pairing_quaternion,sub_sub_cancel]

theorem common_price (h : ⟪quaternion x,quaternion y⟫ = 0) :
    potential (x * arm x y * (y * arm y x)⁻¹) = 1 - 2*c*d := by
  have hh : ⟪quaternion y,quaternion x⟫ = 0 := (real_inner_comm _ _).trans h
  rw [potential_pair,outbound h,outbound hh]
  simp only [bend,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    h,hh,real_inner_self_eq_norm_sq,norm_quaternion]
  ring

theorem single_price (h : ⟪quaternion x,quaternion y⟫ = 0) :
    potential (arm x y) = 1 - c := by
  rw [← WilsonBianchi.potential_conjugate x,potential_pair,outbound h]
  rw [bend,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    norm_quaternion,real_inner_comm,h]
  ring

theorem transverse_price (h : ⟪quaternion x,quaternion y⟫ = 0)
    (h' : ⟪quaternion x,quaternion z⟫ = 0) (hyz : ⟪quaternion y,quaternion z⟫ = 0) :
    potential (arm x y * (arm x z)⁻¹) = d^2 := by
  rw [← WilsonBianchi.potential_conjugate x,
    show x * (arm x y * (arm x z)⁻¹) * x⁻¹ = x * arm x y * (x * arm x z)⁻¹ by group,
    potential_pair,outbound h,outbound h']
  have hh : ⟪quaternion y,quaternion x⟫ = 0 := (real_inner_comm _ _).trans h
  simp only [bend,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    h',hyz,hh,real_inner_self_eq_norm_sq,norm_smul,norm_quaternion]
  norm_num [c,d]


theorem arm_re (h : ⟪quaternion x,quaternion y⟫ = 0) : (quaternion (arm x y)).re = c := by
  have he := single_price h
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re] at he
  linarith

theorem arm_back (h : ⟪quaternion x,quaternion y⟫ = 0) :
    quaternion x * (quaternion (arm x y))⁻¹ = c • quaternion x - d • quaternion y := by
  have he := outbound h
  rw [quaternion_mul,bend] at he
  rw [← quaternion_inv,quaternion_inv_star,Quaternion.star_eq_two_re_sub,arm_re h,
    mul_sub,he,Quaternion.mul_coe_eq_smul]
  module

theorem arm_turn (h : ⟪quaternion x,quaternion y⟫ = 0) :
    quaternion y * quaternion (arm x y) = c • quaternion y - d • quaternion x := by
  have hx : quaternion (arm x y) ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_quaternion]; norm_num)
  have he := outbound h
  rw [quaternion_mul,bend] at he
  have hb := congrArg (· * quaternion (arm x y)) (arm_back h)
  simp only [inv_mul_cancel_right₀ hx,sub_mul,smul_mul_assoc,he] at hb
  have hd : d ≠ 0 := by norm_num [d]
  apply smul_right_injective _ hd
  calc
    _ = c • (c • quaternion x + d • quaternion y) - quaternion x := by
      conv_rhs => rhs; rw [hb]
      module
    _ = _ := by unfold c d; module


/-- The nonzero straight-crossing corrections for one transverse
offset. The connector order affects the last three cases. -/
inductive Offset
  | tangent
  | acrossFirst
  | axialOne
  | axialMany

open Offset

def correction (x y : ℍ) (g : ℍ) : Offset → ℍ
  | tangent => x*g - x
  | acrossFirst => x*g⁻¹*g*g - x*g⁻¹
  | axialOne => bend (-y) x * g*g - bend (-y) x
  | axialMany => -y*g*g - -y

def contribution (t : Offset) : ℝ :=
  match t with
  | tangent => d
  | acrossFirst => 2*d
  | axialOne => 4*c*d^2
  | axialMany => 2*d^2

theorem crossing (h : ⟪quaternion x,quaternion y⟫ = 0) (t : Offset) :
    correction (quaternion x) (quaternion y) (quaternion (arm x y)) t =
      contribution t • quaternion y + (match t with
        | tangent => (c-1)
        | acrossFirst => 0
        | axialOne => (2*c^2*d - 2*d^3)
        | axialMany => (2*c*d)) • quaternion x := by
  have he := outbound h
  rw [quaternion_mul,bend] at he
  have hx : quaternion (arm x y) ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_quaternion]; norm_num)
  cases t <;>
    simp only [correction,contribution,bend,inv_mul_cancel_right₀ hx] <;>
    simp only [add_mul,sub_mul,smul_mul_assoc,
      neg_mul,he,arm_back h,arm_turn h] <;> unfold c d <;> module


theorem signed_corrections {w : SU2} (hw : quaternion w = -quaternion x)
    (h : ⟪quaternion x,quaternion y⟫ = 0) (t : Offset) :
    correction (quaternion x) (quaternion y) (quaternion (arm x y)) t +
    correction (quaternion w) (quaternion y) (quaternion (arm w y)) t =
      (2*contribution t) • quaternion y := by
  have hh : ⟪quaternion w,quaternion y⟫ = 0 := by rw [hw,inner_neg_left,h,neg_zero]
  rw [crossing h,crossing hh,hw]
  module

def liftEnergy := 24*(1-2*c*d) + 48*(1-c) + 96*d^2

theorem liftEnergy_eq : liftEnergy = 197880/10201 := by norm_num [liftEnergy,c,d]

def liftRadius (k : ℕ) :=
  ((2*(k:ℝ)+1) + 6*(k+1:ℝ)*d + 6*(k-1:ℝ)*d^2 + 12*c*d^2)/(2*(k:ℝ)+1)^4

/-- After summing both transverse signs, the axial offsets consist
of one tangent term, k transverse-first terms, a single axial-first
unit offset and k-1 longer axial-first offsets per transverse axis. -/
theorem weighted_sum (k : ℕ) (u : ℍ) :
    ((2*(k:ℝ)+1)^4 * liftRadius k) • u =
      (2*(k:ℝ)+1) • u + (3:ℝ) • ((2*contribution tangent) • u +
        (k:ℝ) • (contribution acrossFirst • u) + contribution axialOne • u +
        ((k:ℝ)-1) • (contribution axialMany • u)) := by
  rw [liftRadius,mul_div_cancel₀ _ (by positivity)]
  simp only [contribution]
  module

theorem first_radius : liftRadius 1 = 2004781/27818127 := by norm_num [liftRadius,c,d]

theorem radius_pos (k : ℕ) : 0 < liftRadius k := by
  unfold liftRadius
  refine div_pos ?_ (by positivity)
  unfold c d
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem radius_cap {k : ℕ} (hk : 1 ≤ k) :
    amp k * liftRadius k ≤ amp 1 * liftRadius 1 := by
  have he : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold amp liftRadius c d
  push_cast
  field_simp
  linarith


theorem radius_le {k : ℕ} (hk : 1 ≤ k) :
    liftRadius k ≤ liftRadius 1 ∧ liftRadius k ≤ 2*(amp k)⁻¹ := by
  have he : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm : amp 1 ≤ amp k :=
    pow_le_pow_left₀ (by positivity) (show (2:ℝ)*(↑(1:ℕ))+1 ≤ 2*(k:ℝ)+1 by
      push_cast; linarith) _
  have ht := radius_cap hk
  refine ⟨le_of_mul_le_mul_left (ht.trans (mul_le_mul_of_nonneg_right hm (radius_pos _).le))
    (amp_pos k),?_⟩
  rw [← div_eq_mul_inv,le_div_iff₀ (amp_pos k),mul_comm]
  exact ht.trans (by rw [first_radius]; norm_num [amp])

theorem prices {k : ℕ} (hk : 1 ≤ k) :
    liftEnergy + 16 * liftRadius k ≤ 571695256/27818127 ∧
    liftEnergy + 32 * liftRadius k ≤ 21705/1000 := by
  have ht := (radius_le hk).1
  rw [first_radius] at ht
  rw [liftEnergy_eq]
  constructor <;> linarith

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths.Lift
