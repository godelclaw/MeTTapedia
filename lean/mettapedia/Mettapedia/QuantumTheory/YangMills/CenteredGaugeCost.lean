import Mettapedia.QuantumTheory.YangMills.CenteredGaugeAverage
import Mettapedia.QuantumTheory.YangMills.CenteredSectionChange
import Mettapedia.QuantumTheory.YangMills.CenteredCellTangent

/-!
# Cost of the averaged site gauge

The average of the connectors costs a single additional discrepancy
per eliminated site. Even a vanishing mean is allowed. Controlling the
cell gauge rotation by this discrepancy and the lifted curvature gives
a bound for the original links without any tree constraints.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.GaugeAverage

open CenteredConnectors CenteredWords CenteredTileBound CellGauge
open CenteredTileBound.Exchange (linkNoise linkNoise_nn)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion quaternion_one norm_quaternion)
open SU2WilsonForwardNoise (square_nonneg)
open Exterior (Config)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ}

def penalty (k : ℕ) {n : Axis → ℕ} [∀ i, NeZero (n i)] (U : Config (dilate k n)) : ℝ :=
  ∑ y, SU2WilsonForwardNoise.square (center (n := n) k U y) 1

theorem penalty_nonneg (U : Config (dilate k n)) : 0 ≤ penalty (n := n) k U :=
  sum_nonneg fun _ _ => square_nonneg _ _

omit [∀ i, NeZero (n i)] in
theorem front_gauge (g : Box n → SU2) (U : Config n) (x : Box n) (i j : Axis) :
    front (gauge (unit _) g U) x i j = front U x i j := by
  rw [two_paths,two_paths]
  simp only [CenteredWords.gauge,mul_assoc,inv_mul_cancel_left,add_right_comm x (unit n j) (unit n i),
    left]
  rw [← mul_assoc,← mul_assoc,right]

theorem energy_gauge (S : Mask n) (g : Box n → SU2) (U : Config n) :
    energy S (gauge (unit _) g U) = energy S U := by
  simp only [energy,charge,front_gauge]

theorem linkNoise_gauge (g : Box (dilate k n) → SU2) (hg : ∀ x, g (anchor k n x) = 1)
    (U : Config (dilate k n)) (V : Config n) :
    linkNoise (gauge (unit _) g U) V univ = linkNoise U V univ := by
  have he (l) : (rectangle k n).center (gauge (unit _) g U) l =
      (rectangle k n).center U l := by
    change (rectangle k n).center (gauge (rectangle k n).fine g U) l = _
    rw [Block.center_gauge]
    simp [rectangle,hg]
  simp only [linkNoise,he]

theorem mean_bound {U : Config (dilate k n)} {r : Box n → Rank} {D : Box n → ℝ}
    (hr : Rooted k r U) (hc : Control k U D) (hd : ∀ x, 0 ≤ D x)
    (x : Box n) {z : Site} (hz : z ∈ tile k) :
    ‖center (n := n) k U (point k n x z) - quaternion 1‖ ≤ (16*(k:ℝ)^2) * D x := by
  let f (p : Rank) := quaternion (run (unit _) U (anchor k n x) (connector (z,p)))
  let s := (univ : Finset Rank)
  have hs : 0 < (#s : ℝ) := by exact_mod_cast card_pos.mpr univ_nonempty
  have hh (p : Rank) : ‖f p - quaternion 1‖ ≤ 4 * (k:ℝ) * (4 * (k:ℝ) * D x) :=
    hr.connector_bound hc hd x (p := (z,p)) (mem_product.mpr ⟨hz,mem_univ _⟩)
  simp only [center,split_point x hz]
  change ‖(#s : ℝ)⁻¹ • (∑ p ∈ s, f p) - quaternion 1‖ ≤ _
  rw [show (#s : ℝ)⁻¹ • (∑ p ∈ s, f p) - quaternion 1 =
        (#s : ℝ)⁻¹ • ∑ p ∈ s, (f p - quaternion 1) by
        rw [sum_sub_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,inv_smul_smul₀ hs.ne'],
      norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ hs]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun p _ => hh p)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]
  ring

theorem mean_copy (V : Config n) (k : ℕ) (y : Box (dilate k n)) :
    center (n := n) k (copy k V) y = 1 := by
  obtain ⟨⟨x,⟨z,hz⟩⟩,rfl⟩ := (point_bij (n := n) k).surjective y
  have h : Control k (copy k V) (fun _ => 0) := by
    intro x z hz i j hj
    exact le_of_eq ((copy_front V x hz i j).trans (ite_eq_right fun e => hj.ne e.2))
  have he := mean_bound (copy_rooted V k (fun _ => Equiv.refl _)) h (fun _ => le_rfl) x hz
  simpa [sub_eq_zero] using he

@[simp] theorem center_anchor (U : Config (dilate k n)) (x : Box n) :
    center (n := n) k U (anchor k n x) = 1 := by
  have hz : (0 : Site) ∈ tile k := by simp [tile,Fintype.mem_piFinset]
  have hp : point k n x 0 = anchor k n x := by ext; simp [point]
  have he (r : Rank) : connector (0,r) = [] := by simp [connector,CenteredWords.segment]
  rw [← hp, ← mean_copy (1 : Config n) k (point k n x 0)]
  simp only [center,split_point x hz,he,run]

theorem deviation (u : SU2) (q : ℍ) :
    gap u 1 ^ 2 ≤ 2 * SU2WilsonForwardNoise.square q 1 + 4 * ‖q - quaternion u‖^2 := by
  have h := pair_square (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub (quaternion u) q (quaternion 1))
  have he : ‖q - quaternion 1‖^2 = SU2WilsonForwardNoise.square q 1 + (‖q‖ - 1)^2 := by
    rw [norm_sub_sq_real, norm_quaternion, real_inner_comm]
    unfold SU2WilsonForwardNoise.square SU2WilsonAveragedKernel.pairing
    ring
  have hd := abs_norm_sub_norm_le q (quaternion u)
  rw [norm_quaternion] at hd
  rw [norm_sub_rev (quaternion u) q,he] at h
  have hf := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hf
  unfold gap
  linarith

theorem mass_action (g : Box n → SU2) (U : Config n) :
    mass U (gauge (unit _) g U) ≤ 16 * ∑ y, gap (g y) 1 ^ 2 := by
  let f (y : Box n) := gap (g y) 1 ^ 2
  have he : 16 * ∑ y, f y = ∑ x, ∑ i, (2 * f x + 2 * f (x + unit n i)) := by
    conv_rhs => simp only [← mul_add,← mul_sum]
    rw [shifted_sum]
    ring
  refine le_trans ?_ he.ge
  refine sum_le_sum fun x _ => sum_le_sum fun i _ => pair_square (norm_nonneg _) ?_
  rw [symm]
  change gap (g x * U (x,i) * (g (x + unit n i))⁻¹) _ ≤ _
  have h := gap_mul (g x * U (x,i)) (g (x + unit n i))⁻¹ (1 * U (x,i)) 1
  rwa [right,one_mul,mul_one,gap_inv] at h

def framePrice (k : ℕ) := 4 * (2*(k:ℝ)+1)^4 * (16*(k:ℝ)^2)^2

variable {g : Box (dilate k n) → SU2} {r : Box n → Rank} {U : Config (dilate k n)}

set_option maxHeartbeats 600000 in
theorem frame_bound (hg : ∀ x, g (anchor k n x) = 1)
    (hr : Rooted k r (gauge (unit _) g U)) (S : Mask n) :
    ∑ y, gap (g y) 1 ^ 2 ≤ 2 * penalty (n := n) k U +
      framePrice k * energy (liftMask k S) U := by
  let W := gauge (unit _) g U
  have hc := control_cell k S W
  let D := cellNorm k S W
  have hh (x : Box n) (z : Site) (hz : z ∈ tile k) :
      ‖center (n := n) k U (point k n x z) - quaternion (g (point k n x z))‖ ≤
        (16*(k:ℝ)^2) * D x := by
    have hu := mean_bound hr hc (fun _ => Real.sqrt_nonneg _) x hz
    rw [center_gauge,hg] at hu
    have he (y) : SU2WilsonAveragedKernel.frame 1 (g y) (quaternion (g y)) = quaternion 1 := by
      rw [SU2WilsonAveragedKernel.frame_quaternion,one_mul,mul_inv_cancel]
    rw [← he (point k n x z), ← map_sub, LinearIsometryEquiv.norm_map] at hu
    exact hu
  let cost := fun y => SU2WilsonForwardNoise.square (center (n := n) k U y) 1
  calc
    _ = ∑ x, ∑ z ∈ tile k, gap (g (point k n x z)) 1 ^ 2 :=
      (cells k (fun y => gap (g y) 1 ^ 2)).symm
    _ ≤ ∑ x, ∑ z ∈ tile k, (2 * cost (point k n x z) + 4 * ((16*(k:ℝ)^2) * D x)^2) := by
      exact sum_le_sum fun x _ => sum_le_sum fun z hz => (deviation _ _).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hh x z hz) 2) (by norm_num)))
    _ = _ := by
      simp only [sum_add_distrib,← mul_sum,cells, sum_const,nsmul_eq_mul,tile_card,mul_pow]
      unfold D W
      rw [cellNorm_sq,energy_gauge]
      unfold framePrice penalty cost
      push_cast
      ring

def price (k : ℕ) : ℝ :=
  64 + 32 * framePrice k + 2 * (2*(k:ℝ)+1)^3 * localPrice k

theorem price_one (k : ℕ) : 1 ≤ price k := by
  have hl := localPrice_nn k
  unfold price framePrice
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (by norm_num) (by positivity)) (by positivity)

theorem frame_exists (k : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)] (U : Config (dilate k n)) :
    ∃ (g : Box (dilate k n) → SU2) (r : Box n → Rank), (∀ x, g (anchor k n x) = 1) ∧
      Rooted k r (gauge (unit _) g U) := by
  let r := fun _ : Box n => Equiv.refl (Fin 4)
  refine ⟨CellGauge.frame k r U,r,frame_anchor _ _ _,?_⟩
  rw [← section_eq]
  exact rooted_fix _ _ _

/-- No condition on the individual links, the retained plaquettes
or either of the two kinds of path means. -/
theorem one_step (k : ℕ) (U : Config (dilate k n)) (V : Config n) (S : Mask n) :
    mass U (copy k V) ≤ price k * (energy (liftMask k S) U + linkNoise U V univ +
      penalty (n := n) k U) := by
  obtain ⟨g,r,hg,hr⟩ := frame_exists k n U
  have hw := hr.budget S V
  rw [energy_gauge,linkNoise_gauge g hg] at hw
  have he := mass_triangle U (gauge (unit _) g U) (copy k V)
  have hy := (mass_action g U).trans
    (mul_le_mul_of_nonneg_left (frame_bound hg hr S) (by norm_num))
  have hs := energy_nn (liftMask k S) U
  have ht := linkNoise_nn univ V U
  have hp := penalty_nonneg (k := k) (n := n) U
  have hf : 0 ≤ framePrice k := by unfold framePrice; positivity
  have hl := localPrice_nn k
  rw [price]
  linarith only [he, hw, hy, hs, ht, mul_nonneg hf (add_nonneg ht hp),
    mul_nonneg (show 0 ≤ (2*(k:ℝ)+1)^3 * localPrice k by positivity) hp]

theorem retained (k : ℕ) (U : Config (dilate k n)) (V : Config n) (S : Mask n) :
    energy S V ≤ energyPrice k * (energy (liftMask k S) U + linkNoise U V univ) := by
  obtain ⟨g,r,hg,hr⟩ := frame_exists k n U
  have hw := hr.energy_step S V
  rwa [energy_gauge,linkNoise_gauge g hg] at hw

/-- The factor is paid once per elementary step of a group. -/
def factor (k : ℕ) :=
  2 * price k + (1 + 2 * (2*(k:ℝ)+1)^3) * energyPrice k

theorem factor_one (k : ℕ) : 1 ≤ factor k := by
  have he := energyPrice_one k
  have hp := price_one k
  exact le_add_of_le_of_nonneg (by linarith) (mul_nonneg (by positivity) (zero_le_one.trans he))

/-- The sum of the squared link distances accumulated at all levels
also bounds the distance at the first one. -/
theorem step {V R : Config n} {S : Mask n} {N D : ℝ} {m : ℕ}
    (hn : 0 ≤ N) (hd : mass V R ≤ D) (h : D ≤ factor k ^ m * (energy S V + N)) :
    mass U (copy k R) + D ≤ factor k ^ (m+1) *
      (energy (liftMask k S) U + ((linkNoise U V univ + penalty (n := n) k U) + N)) := by
  let L := energy (liftMask k S) U + linkNoise U V univ + penalty (n := n) k U
  have hL : 0 ≤ L := add_nonneg (add_nonneg (energy_nn _ _) (linkNoise_nn _ _ _)) (penalty_nonneg _)
  have he := energyPrice_one k
  have hf := one_le_pow₀ (factor_one k) (n := m)
  have h₁ : energy S V + N ≤ energyPrice k * (L+N) := by
    rw [mul_add]
    refine add_le_add ((retained k U V S).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (penalty_nonneg _)) (zero_le_one.trans he)))
      (le_mul_of_one_le_left hn he)
  have h₂ : D ≤ factor k ^ m * (energyPrice k * (L+N)) :=
    h.trans (mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hf))
  have h₃ : mass U (copy k V) ≤ price k * (factor k ^ m * (L+N)) :=
    (one_step k U V S).trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right hn).trans (le_mul_of_one_le_left (add_nonneg hL hn) hf))
      (zero_le_one.trans (price_one k)))
  have ht := mass_triangle U (copy k V) (copy k R)
  rw [scale_mass] at ht
  have ha := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*(2*(k:ℝ)+1)^3)
  have hb := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1 + 2*(2*(k:ℝ)+1)^3)
  rw [pow_succ',← add_assoc,← add_assoc]
  change mass U (copy k R) + D ≤ factor k * factor k ^ m * (L+N)
  conv_rhs => lhs; lhs; rw [factor]
  linarith only [ht,h₃,ha,hb]

open Filter
open scoped Topology

def rate (k : ℕ) {n : Axis → ℕ} [∀ i, NeZero (n i)] (U : ℝ → Config (dilate k n)) :=
  ∑ y, speed (fun t => center (n := n) k (U t) y)

theorem penalty_limit {X : ℝ → Config (dilate k n)} {V : Config n}
    (h : Smooth X) (h0 : X 0 = copy k V) :
    Tendsto (fun t => penalty (n := n) k (X t) / t^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (rate (n := n) k X)) := by
  simp only [penalty,rate,sum_div]
  refine tendsto_finsetSum _ fun y _ => ?_
  let f := fun t => center (n := n) k (X t) y
  have hc : DifferentiableAt ℝ f 0 := by
    let p := splitCell k n y
    change DifferentiableAt ℝ ((Fintype.card Rank : ℝ)⁻¹ • (fun t =>
      ∑ r : Rank, quaternion (run (unit _) (X t) (anchor k n p.1) (connector (p.2.val,r))))) 0
    exact DifferentiableAt.const_smul (DifferentiableAt.fun_sum (fun _ _ => h.run _ _)) _
  have he : f 0 = 1 := by unfold f; rw [h0,mean_copy]
  refine (speed_limit hc he).congr' (Eventually.of_forall fun t => ?_)
  simp only [f,SU2WilsonForwardNoise.square,SU2WilsonAveragedKernel.pairing_eq_re,
    quaternion_one,one_mul,Quaternion.re_star]

/-- Building from the held terminal field toward the finest lattice.
All links, including those on coordinate trees, may vary. Each group
uses its actual arithmetic connector means and crossing means. -/
inductive Lift (k : ℕ) : ℕ → ∀ {n : Axis → ℕ}, (ℝ → Config n) →
    Mask n → ℝ → ℝ → Prop where
  | stop {n : Axis → ℕ} (V : Config n) :
      Lift k 0 (fun _ => V) (fun _ _ _ => False) 0 0
  | add {n : Axis → ℕ} [∀ i, NeZero (n i)] {m : ℕ}
      {X : ℝ → Config (dilate k n)} {V : ℝ → Config n}
      {S : Mask n} {N D : ℝ}
      (hx : Smooth X) (h0 : X 0 = copy k (V 0))
      (h : Lift k m V S N D) :
      Lift k (m+1) X (liftMask k S) ((drift X V + rate (n := n) k X) + N) (kinetic X + D)

variable {m : ℕ} {V : ℝ → Config n} {S : Mask n} {N D : ℝ}

omit [∀ i, NeZero (n i)] in
theorem Lift.smooth (h : Lift k m V S N D) : Smooth V := by
  cases h with
  | stop => intro l; exact differentiableAt_const _
  | add hx => exact hx

omit [∀ i, NeZero (n i)] in
theorem Lift.zero (h : Lift k m V S N D) :
    ∀ x i j, S x i j → front (V 0) x i j = 0 := by
  induction h with
  | stop => simp
  | @add n hn m X V S N D hx h0 h ih =>
    intro y i j hy
    obtain ⟨⟨x,⟨z,hz⟩⟩,rfl⟩ := (point_bij (n := n) k).surjective y
    rw [h0,copy_front _ x hz]
    split
    · exact ih x i j ((lift_point S x hz i j).mp hy ‹_›)
    · rfl

theorem Lift.compare (h : Lift k m V S N D) :
    ∃ B C : ℝ → ℝ, (∀ t, 0 ≤ B t ∧ mass (V t) (V 0) ≤ C t ∧
        C t ≤ factor k ^ m * (energy S (V t) + B t)) ∧
      Tendsto (fun t => B t / t^2) (𝓝[≠] (0:ℝ)) (𝓝 N) ∧
      Tendsto (fun t => C t / t^2) (𝓝[≠] (0:ℝ)) (𝓝 D) := by
  rename_i hsize
  revert hsize
  induction h with
  | stop V =>
    intro
    exact ⟨0,0,fun _ => by simp [mass,gap,energy,CellGauge.charge], by simp, by simp⟩
  | @add n hn m X V S N D hx h0 h ih =>
    intro
    obtain ⟨B,C,hb,hN,hD⟩ := ih
    refine ⟨fun t => (linkNoise (X t) (V t) univ + penalty (n := n) k (X t)) + B t,
      fun t => mass (X t) (X 0) + C t, fun t => ?_,?_,?_⟩
    · rw [h0]
      exact ⟨add_nonneg (add_nonneg (linkNoise_nn ..) (penalty_nonneg _)) (hb t).1,
        le_add_of_nonneg_right ((mass_nn ..).trans (hb t).2.1),
        step (hb t).1 (hb t).2.1 (hb t).2.2⟩
    · simp only [add_div]
      exact ((h.smooth.noise_limit hx h0).add (penalty_limit hx h0)).add hN
    · simp only [add_div]
      exact hx.mass_limit.add hD

/-- Volume-independent Rayleigh bound at every repeated copy,
including for the compression to any set of active coordinates. -/
theorem Lift.coercive (h : Lift k m V S N D) :
    D ≤ factor k ^ m * (curvature S V + N) := by
  obtain ⟨B,C,hb,hN,hD⟩ := h.compare
  have he := h.smooth.energy_limit h.zero
  refine le_of_tendsto_of_tendsto' hD (tendsto_const_nhds.mul (he.add hN)) fun t => ?_
  simpa only [mul_div_assoc,add_div] using
    (div_le_div_of_nonneg_right (hb t).2.2 (sq_nonneg t))

/-- The factor on the face sum is half the direct allocation because
both orders occur. The noise weight applies also to the gauge rows. -/
theorem Lift.direct (h : Lift k m V S N D) {d σ : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ σ) :
    min (d/2) σ / (factor k ^ m) * D ≤ d/2 * curvature S V + σ * N := by
  obtain ⟨B,C,hb,hN,hD⟩ := h.compare
  have hn : 0 ≤ N := ge_of_tendsto' hN (fun t => div_nonneg (hb t).1 (sq_nonneg _))
  have he : 0 ≤ curvature S V := ge_of_tendsto' (h.smooth.energy_limit h.zero)
    (fun t => div_nonneg (energy_nn _ _) (sq_nonneg _))
  have hw : 0 < factor k ^ m := zero_lt_one.trans_le (one_le_pow₀ (factor_one _))
  refine (mul_le_mul_of_nonneg_left h.coercive (by positivity :
    0 ≤ min (d/2) σ / (factor k ^ m))).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ hw.ne', mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) he)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hn)

/-- All left tangents are realized. No tree constraints are imposed. -/
theorem Lift.rotate (h : Lift k m V S N D)
    (u : Box (dilate k n) × Axis → SU2WilsonCoordinates.Vector) :
    let X := CellGauge.turn (copy k (V 0)) u
    Lift k (m+1) X (liftMask k S) ((drift X V + rate (n := n) k X) + N)
      ((∑ x, ∑ i, ‖u (x,i)‖^2) + D) := by
  rw [← kinetic_turn (copy k (V 0)) u]
  refine .add (fun l => (turn_deriv _ _ l).differentiableAt) ?_ h
  funext l
  simp [CellGauge.turn]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.GaugeAverage
