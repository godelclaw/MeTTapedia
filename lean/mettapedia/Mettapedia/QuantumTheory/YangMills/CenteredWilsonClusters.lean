import Mettapedia.ProbabilityTheory.PairedShift
import Mettapedia.QuantumTheory.YangMills.WilsonObservationVolume

/-!
# Large plaquette patterns in a centered Wilson history

Each tested plaquette has a distinguished link not read by any other
test. Opposite rotations of this link force a large chord whenever
the original chord was small. The bound applies to the actual law
after any number of steps and pays only for the last precision.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential)
open SU2WilsonCoordinates (quaternion quaternion_one norm_quaternion_sub_one_sq
  expChart potential_expChart Vector)
open CenteredTileBound (gap right triangle)
open StrongCouplingCrossing (holonomy)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open Wall (Variation Config)
open Mettapedia.ProbabilityTheory

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]

theorem pair_entry {β : ℝ} (hb : 0 ≤ β) :
    PairBound (wilson (unit n) β) (24*β) := by
  intro X U
  simp only [wilson,ContinuousMap.coe_mk, log_exp]
  linarith only [mul_le_mul_of_nonneg_left (opposite_action (unit n) X U) hb]

theorem pair_output {s : ℝ} (k : ℕ) (hs : 0 ≤ s)
    {G : C(Config (dilate k n),ℝ)} (hw : ∀ U, 0 < G U) :
    PairBound ((rectangle k n).output s G) (4*s) := by
  intro X U
  have hh := output_variation k hs hw X (by simp) U
  unfold Wall.square at hh
  have ha := sum_le_sum (s := univ) (fun l _ => angle_sq (X l))
  rw [← mul_sum] at ha
  linarith only [hh,mul_le_mul_of_nonneg_left ha hs]

private theorem find_turn {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ r : SU2, gap r 1 = 2*t ∧ potential r = 2*t^2 := by
  let a := 1-2*t^2
  have ha : -1 ≤ a := by unfold a; nlinarith
  have hb : a ≤ 1 := by unfold a; nlinarith
  let v : Vector := EuclideanSpace.single (0 : Fin 3) (arccos a)
  have hv : ‖v‖ = arccos a := by
    simp [v, Real.norm_of_nonneg (arccos_nonneg a)]
  have he : potential (expChart v) = 2*t^2 := by
    rw [potential_expChart,hv,cos_arccos ha hb]
    unfold a
    ring
  refine ⟨expChart v,?_,he⟩
  have hp : gap (expChart v) 1 ^ 2 = 2 * potential (expChart v) := by
    rw [gap,quaternion_one,norm_quaternion_sub_one_sq]
  rw [he] at hp
  have hd : 0 ≤ gap (expChart v) 1 := norm_nonneg _
  nlinarith

abbrev Boundary (n : Axis → ℕ) := Fin 4 → Box n × Axis

/-- Boundary in plaquette order, with the first edge distinguished. -/
def large (P : Boundary n) (t : ℝ) :=
  {U : Config n | t ≤ gap (holonomy (U ∘ P)) 1}

private theorem large_measurable (P : Boundary n) (t : ℝ) : MeasurableSet (large P t) := by
  refine measurableSet_le measurable_const (Continuous.measurable ?_)
  unfold gap holonomy
  simp only [Function.comp_apply]
  fun_prop

private def turn (P : Boundary n) (r : SU2) : Config n :=
  Function.update 1 (P 0) r

private theorem turn_sum (P : Boundary n) (r : SU2) :
    ∑ i, potential (turn P r i) = potential r := by
  rw [sum_eq_single (P 0)]
  · simp [turn]
  · intro j _ hj
    rw [turn,Function.update_of_ne hj]
    change potential (1:SU2) = 0
    simp [SU2WilsonBlockIntegration.Thermal.potential_eq,
      SU2WilsonCoordinates.scalar_eq_quaternion_re,quaternion_one]
  · simp


omit [∀ i, NeZero (n i)] in
private theorem force {P : Boundary n} (hp : Function.Injective P)
    {r : SU2} {t : ℝ} (hr : gap r 1 = 2*t)
    {U : Config n} (hu : U ∉ large P t) (X : Config n)
    (hx : X (P 0) = r) (hy : ∀ l, l ≠ P 0 → X l = 1) :
    X * U ∈ large P t := by
  let A := holonomy (U ∘ P)
  have he : holonomy ((X*U) ∘ P) = r*A := by
    have hh (i : Fin 4) (hi : i ≠ 0) := hy (P i) (hp.ne hi)
    simp only [A,holonomy,Function.comp_apply,Pi.mul_apply,hx,
      hh 1 (by decide),hh 2 (by decide),hh 3 (by decide),one_mul,mul_assoc]
  change t ≤ gap (holonomy ((X*U) ∘ P)) 1
  rw [he]
  have hi := triangle (r*A) 1 A
  have hb := right r 1 A
  rw [one_mul,hr] at hb
  have hf : gap A 1 < t := not_le.mp hu
  rw [CenteredTileBound.symm 1 A] at hi
  linarith

omit [∀ i, NeZero (n i)] in
private theorem fixed {P Q : Boundary n} (hp : ∀ l, Q l ≠ P 0)
    (U X : Config n) (hy : ∀ l, l ≠ P 0 → X l = 1) (t : ℝ) :
    (X*U ∈ large Q t ↔ U ∈ large Q t) := by
  have he : (X*U) ∘ Q = U ∘ Q := by
    funext l
    simp [hy (Q l) (hp l)]
  simp [large,he]

private theorem preserving (Y : Config n) :
    MeasurePreserving (fun U : Config n => Y * U) volume volume :=
  measurePreserving_pi (fun _ => volume) (fun _ => volume)
    (fun l => measurePreserving_mul_left volume (Y l))

variable {ι κ : Type*}

/-- Missing at least one large face in each of a collection of patches.
The chosen first link of each test is absent from every other boundary.
The four links within a single boundary are distinct. -/
theorem PairBound.avoid {W : C(Config n,ℝ)} {z t : ℝ}
    (hp : PairBound W z) (hw : ∀ U, 0 < W U) (ht : 0 ≤ t) (hu : t ≤ 1)
    (P : ι → κ → Boundary n) (hs : ∀ i j, Function.Injective (P i j))
    (hf : ∀ i j a b, (i,j) ≠ (a,b) → ∀ l, P a b l ≠ P i j 0)
    (S : Finset ι) (T : Finset κ) :
    (∫ U in ⋂ i ∈ S, (⋂ j ∈ T, large (P i j) t)ᶜ, W U) ≤
      (1-((1+Real.exp (z*(2*t^2)))⁻¹)^T.card)^S.card * ∫ U, W U := by
  obtain ⟨r,hr,hc⟩ := find_turn ht hu
  have hr' : gap r⁻¹ 1 = 2*t := by
    have hh := right r⁻¹ 1 r
    rw [inv_mul_cancel,one_mul,CenteredTileBound.symm 1 r,hr] at hh
    exact hh.symm
  let Y (i : ι) (j : κ) := turn (P i j) r
  have ho (i j) (l) (hl : l ≠ P i j 0) : Y i j l = 1 := by simp [Y,turn,hl]
  have ho' (i j) (l) (hl : l ≠ P i j 0) : (Y i j)⁻¹ l = 1 := by simp [ho i j l hl]
  refine PairedShift.avoid hw (integrable_continuous_fun volume W.continuous)
    (fun i j => large_measurable (P i j) t)
    (fun i j => preserving (Y i j)) (fun i j => preserving (Y i j)⁻¹) ?_ ?_ ?_ S T
  · intro i j U h
    exact ⟨force (hs i j) hr h _ (by simp [Y,turn]) (ho i j),
      force (hs i j) hr' h _ (by simp [Y,turn]) (ho' i j)⟩
  · intro i j a b h U
    exact ⟨fixed (hf i j a b h) U _ (ho i j) _,fixed (hf i j a b h) U _ (ho' i j) _⟩
  · intro i j U
    have hy := hp (Y i j) U
    rw [show (∑ l, potential (Y i j l)) = 2*t^2 from (turn_sum _ _).trans hc] at hy
    rwa [mul_assoc 2 z] at hy


/-- Cost of a chord test at entry or after a final centered integration.
The list of parameters is in reverse chronological order. -/
def patchPrice (β : ℝ) : Schedule → ℝ
  | [] => 24*β
  | (_,s)::_ => 4*s

theorem pair_history {β : ℝ} {a : Schedule} (h : 0 ≤ patchPrice β a) :
    PairBound (evolve β n a) (patchPrice β a) := by
  cases a with
  | nil =>
    simp only [patchPrice] at h
    exact pair_entry (by linarith : 0 ≤ β)
  | cons p a =>
    obtain ⟨k,s⟩ := p
    simp only [patchPrice] at h
    exact pair_output k (by linarith : 0 ≤ s) (evolve_pos β (dilate k n) a)

/-- Different sites on a common coordinate slice give tests with
private first links, even for adjacent sites. No shape constraint
on the subsets of the slice is required. -/
theorem avoid_patches {β t : ℝ} {r : Schedule} (h : 0 ≤ patchPrice β r)
    (ht : 0 ≤ t) (hu : t ≤ 1) (hn : ∀ i, 1 < n i)
    (μ ν : Axis) (hm : μ ≠ ν)
    (x : ι → κ → Box n) (hx : Function.Injective (Function.uncurry x))
    (hv : ∀ i j, x i j ν = 0)
    (S : Finset ι) (T : Finset κ) :
    let W := evolve β n r
    let P i j := faceLinks (unit n) (x i j) μ ν
    (∫ U in ⋂ i ∈ S, (⋂ j ∈ T, large (P i j) t)ᶜ, W U) ≤
      (1-((1+Real.exp (patchPrice β r*(2*t^2)))⁻¹)^T.card)^S.card * ∫ U, W U := by
  let P i j := faceLinks (unit n) (x i j) μ ν
  refine (pair_history h).avoid (evolve_pos _ _ _) ht hu P ?_ ?_ S T
  · have hh (a : Axis) : unit n a ≠ 0 := by
      let : Fact (1 < n a) := ⟨hn _⟩
      intro he
      simpa [unit] using congrFun he a
    intro i j k l
    fin_cases k <;> fin_cases l <;>
      simp [P,faceLinks,hm,Ne.symm hm,hh]
  · intro i j a b hij l
    have hh : x a b ≠ x i j := hx.ne (show (a,b) ≠ (i,j) from hij.symm)
    have hh' : x a b + unit n ν ≠ x i j := by
      let : Fact (1 < n ν) := ⟨hn _⟩
      intro he
      simpa [hv,unit] using congrFun he ν
    fin_cases l <;> simp [P,faceLinks,hh,hh',Ne.symm hm]

/-- Any positive excess of the log number of patches over the
price of marking every face in one patch gives a double exponential. -/
theorem patch_miss {N l : ℕ} {u a : ℝ} (hu : 0 ≤ u)
    (h : Real.exp (a+l*(Real.log 2+u)) ≤ N) :
    (1-((1+Real.exp u)⁻¹)^l)^N ≤ Real.exp (-Real.exp a) := by
  let z := 1 + Real.exp u
  have hz : 0 < z := by unfold z; positivity
  have hs : z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by unfold z; linarith [exp_pos u])
  have ht : z ≤ Real.exp (Real.log 2 + u) := by
    rw [exp_add,exp_log (by norm_num)]
    unfold z
    linarith [Real.one_le_exp_iff.mpr hu]
  have hN : Real.exp a ≤ N * (z⁻¹)^l := by
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    rw [exp_add,Real.exp_nat_mul] at h
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le ht l) (exp_pos a).le).trans h
  have he : 1 - (z⁻¹)^l ≤ Real.exp (-(z⁻¹)^l) := by
    linarith [Real.add_one_le_exp (-(z⁻¹)^l)]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (by positivity) hs)) he N).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_neg]
  exact neg_le_neg hN

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume
