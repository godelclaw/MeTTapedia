import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedGap
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedPaths
import Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge

/-!
# The linearization of the actual common-endpoint SU(2) paths

The ordered connectors agree with the existing coordinate-path gauge.
The anchored averaged derivative transports anchor-restricted gauge
potentials. The connector-free averaged operator transports cell averages.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical Quaternion
open Finset
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLinearization
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock SU2WilsonAveragedPaths
open SU2WilsonBlockPilot SU2WilsonCoordinates
variable {n : ℕ}
section GroupConnector
variable {E : Type*} [Group E]
lemma connector_eq_coordinateGauge (U : Link 4 (doubleIndex n) → E) (x : Site 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    connector U x ε = WilsonBlockGauge.coordinateGauge U (MaxwellAveragedBlock.cellPoint x ε) := by
  have hc : MaxwellAveragedBlock.cellPoint x ε = embed x (Cell.corner ε) := by
    funext i
    change doubleCoordinate n (x i)+(ε i).val = doubleCoordinate n (x i)+(Cell.corner ε i).val
    rw [Cell.corner_apply]
  rw [hc,WilsonBlockGauge.coordinateGauge_embed]
  have hb : ε = ![ε 0,ε 1,ε 2,ε 3] := by ext i; fin_cases i <;> rfl
  rw [hb]
  generalize ε 0 = a, ε 1 = b, ε 2 = c, ε 3 = d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [connector,directions,walk,WilsonBlockGauge.Cell.transport,WilsonBlockGauge.cellField,
      Cell.pathOrigin,Cell.corner,WilsonDyadicGeometry.doubleSite,step,Pi.add_def,mul_assoc] <;>
    congr 6 <;> ext i <;> fin_cases i <;> simp [WilsonMaxwellBlock.embed,WilsonDyadicGeometry.doubleSite]

end GroupConnector

section AdditivePaths
variable {V : Type*} [AddCommGroup V]

def walkSum (A : Link 4 n → V) (x : Site 4 n) : List (Fin 4) → V
  | [] => 0
  | μ::ds => A (x,μ)+walkSum A (x+step μ) ds

lemma walk_ofAdd (A : Link 4 n → V) (x : Site 4 n) (ds : List (Fin 4)) :
    walk (fun l => Multiplicative.ofAdd (A l)) x ds = Multiplicative.ofAdd (walkSum A x ds) := by
  induction ds generalizing x with
  | nil => rfl
  | cons μ ds ih => simp only [walk,walkSum,ih,ofAdd_add]

lemma walkSum_connector (A : Link 4 (doubleIndex n) → V) (x : Site 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    walkSum A (doubleSite x) (directions ε) = gaugePotential A (MaxwellAveragedBlock.cellPoint x ε) := by
  have h := congrArg Multiplicative.toAdd (connector_eq_coordinateGauge (fun l => Multiplicative.ofAdd (A l)) x ε)
  simpa only [connector,walk_ofAdd,toAdd_ofAdd,WilsonBlockGauge.coordinateGauge,
    WilsonBlockGauge.pathFactor,toAdd_mul,apply_ite,toAdd_one,
    gaugePotential,Fin.sum_univ_four] using h

lemma walkSum_gradient (φ : Site 4 n → V) (x : Site 4 n) (ds : List (Fin 4)) :
    walkSum (gradient φ) x ds = φ (endpoint x ds)-φ x := by
  induction ds generalizing x with
  | nil => simp [walkSum,endpoint]
  | cons μ ds ih => simp only [walkSum,endpoint,ih,gradient]; abel

lemma walkSum_map {W : Type*} [AddCommGroup W] (f : V →+ W) (A : Link 4 n → V)
    (x : Site 4 n) (ds : List (Fin 4)) :
    walkSum (fun l => f (A l)) x ds = f (walkSum A x ds) := by
  induction ds generalizing x with
  | nil => exact f.map_zero.symm
  | cons μ ds ih => simp only [walkSum,ih,map_add]

def pathSum (A : Link 4 (doubleIndex n) → V) (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) : V :=
  walkSum A (doubleSite l.1) (directions ε)+A (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)+
    A (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2)-walkSum A (doubleSite (l.1+step l.2)) (directions ε)

lemma pathSum_eq_rooted_pair (A : Link 4 (doubleIndex n) → V) (l : Link 4 n)
    (ε : MaxwellAveragedBlock.Cell 4) :
    pathSum A l ε = MaxwellAveragedGap.rooted A (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)+
      MaxwellAveragedGap.rooted A (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2) := by
  simp only [pathSum,walkSum_connector,MaxwellAveragedGap.rooted,Pi.sub_apply,gradient,
    MaxwellAveragedBlock.cellPoint_step]
  abel

lemma pathSum_gradient (φ : Site 4 (doubleIndex n) → V) (l : Link 4 n)
    (ε : MaxwellAveragedBlock.Cell 4) :
    pathSum (gradient φ) l ε = gradient (fun x => φ (doubleSite x)) l := by
  simp only [pathSum,walkSum_gradient,endpoint_directions,gradient,MaxwellAveragedBlock.cellPoint_step]
  abel

lemma pathSum_map {W : Type*} [AddCommGroup W] (f : V →+ W)
    (A : Link 4 (doubleIndex n) → V) (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    pathSum (fun l => f (A l)) l ε = f (pathSum A l ε) := by
  simp only [pathSum,walkSum_map,map_add,map_sub]

end AdditivePaths

theorem block_eq_average_pathSum (A : Link 4 (doubleIndex n) → ℝ) (l : Link 4 n) :
    MaxwellAveragedGap.block A l = (1/16:ℝ)*∑ ε : MaxwellAveragedBlock.Cell 4, pathSum A l ε := by
  simp_rw [pathSum_eq_rooted_pair]
  rfl

/-- The gauge potential is restricted to anchors for the actual path block. -/
theorem block_gradient (φ : Site 4 (doubleIndex n) → ℝ) :
    MaxwellAveragedGap.block (gradient φ) = gradient (fun x => φ (doubleSite x)) := by
  funext l
  rw [block_eq_average_pathSum]
  simp_rw [pathSum_gradient]
  norm_num [MaxwellAveragedBlock.Cell]
  ring

theorem block_gradient_zero_iff (φ : Site 4 (doubleIndex n) → ℝ) :
    MaxwellAveragedGap.block (gradient φ)=0 ↔ FiberGauge n φ := by
  rw [block_gradient,FiberGauge,linearBlock_gradient]

section Derivatives

local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

lemma walk_one (x : Site 4 n) (ds : List (Fin 4)) : walk (1 : Link 4 n → SU2) x ds = 1 := by
  induction ds generalizing x with
  | nil => rfl
  | cons μ ds ih => simp only [walk,Pi.one_apply,ih,one_mul]

lemma walk_at_zero (U : ℝ → Link 4 n → SU2) (hU : ∀ l, U 0 l=1) (x : Site 4 n) (ds : List (Fin 4)) :
    walk (U 0) x ds = 1 := by
  have he : U 0=1 := funext hU
  rw [he,walk_one]

lemma connector_at_zero (U : ℝ → Link 4 (doubleIndex n) → SU2) (hU : ∀ l, U 0 l=1)
    (x : Site 4 n) (ε : MaxwellAveragedBlock.Cell 4) : connector (U 0) x ε=1 :=
  walk_at_zero U hU _ _

lemma hasDerivAt_walk (U : ℝ → Link 4 n → SU2) (D : Link 4 n → ℍ) (hU : ∀ l, U 0 l=1)
    (hdU : ∀ l, HasDerivAt (fun t => quaternion (U t l)) (D l) 0) (x : Site 4 n) (ds : List (Fin 4)) :
    HasDerivAt (fun t => quaternion (walk (U t) x ds)) (walkSum D x ds) 0 := by
  induction ds generalizing x with
  | nil => simpa only [walk,walkSum,quaternion_one] using hasDerivAt_const (0:ℝ) (1:ℍ)
  | cons μ ds ih =>
    have h := (hdU (x,μ)).mul (ih (x+step μ))
    convert! h using 1 <;>
      simp only [walk,quaternion_mul,hU,quaternion_one,walk_at_zero U hU,walkSum,mul_one,one_mul] <;>
      funext t <;> rfl

lemma quaternion_inv_star (v : SU2) : quaternion v⁻¹=star (quaternion v) := by
  rw [quaternion_inv,Quaternion.inv_def,normSq_quaternion]
  simp

lemma star_gaugePotential (D : Link 4 (doubleIndex n) → ℍ) (hD : ∀ l, star (D l) = -D l)
    (x : Site 4 (doubleIndex n)) : star (gaugePotential D x) = -gaugePotential D x := by
  simp only [gaugePotential,star_sum,apply_ite,hD,star_zero,← sum_neg_distrib]
  apply sum_congr rfl
  intro μ _
  split_ifs <;> simp

lemma hasDerivAt_path (U : ℝ → Link 4 (doubleIndex n) → SU2) (D : Link 4 (doubleIndex n) → ℍ)
    (hU : ∀ l, U 0 l=1) (hdU : ∀ l, HasDerivAt (fun t => quaternion (U t l)) (D l) 0)
    (hD : ∀ l, star (D l) = -D l) (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    HasDerivAt (fun t => quaternion (path (U t) l ε)) (pathSum D l ε) 0 := by
  have hc (x : Site 4 n) : HasDerivAt (fun t => quaternion (connector (U t) x ε))
      (gaugePotential D (MaxwellAveragedBlock.cellPoint x ε)) 0 := by
    simpa only [connector,walkSum_connector] using hasDerivAt_walk U D hU hdU (doubleSite x) (directions ε)
  have h := (((hc l.1).mul (hdU (MaxwellAveragedBlock.cellPoint l.1 ε,l.2))).mul
    (hdU (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2))).mul (hc (l.1+step l.2)).star
  convert! h using 1 <;>
    simp only [path,quaternion_mul,quaternion_inv_star,hU,connector_at_zero U hU,quaternion_one,
      star_one,mul_one,one_mul,pathSum,walkSum_connector,star_gaugePotential D hD,sub_eq_add_neg,Pi.mul_apply] <;>
    funext t <;> rfl

def tangentMean (D : Link 4 (doubleIndex n) → ℍ) (l : Link 4 n) : ℍ :=
  (1/16:ℝ) • ∑ ε : MaxwellAveragedBlock.Cell 4, pathSum D l ε

/-- The derivative is computed for the actual ordered SU(2) path mean. -/
theorem hasDerivAt_mean (U : ℝ → Link 4 (doubleIndex n) → SU2) (D : Link 4 (doubleIndex n) → ℍ)
    (hU : ∀ l, U 0 l=1) (hdU : ∀ l, HasDerivAt (fun t => quaternion (U t l)) (D l) 0)
    (hD : ∀ l, star (D l) = -D l) (l : Link 4 n) :
    HasDerivAt (fun t => mean (U t) l) (tangentMean D l) 0 := by
  exact (HasDerivAt.fun_sum (u := (univ : Finset (MaxwellAveragedBlock.Cell 4)))
    (fun ε _ => hasDerivAt_path U D hU hdU hD l ε)).const_smul (1/16:ℝ)

end Derivatives

def colorBlock (A : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) : Vector :=
  (1/16:ℝ) • ∑ ε : MaxwellAveragedBlock.Cell 4, pathSum A l ε

theorem colorBlock_apply (A : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) (i : Fin 3) :
    colorBlock A l i = MaxwellAveragedGap.block (fun e => A e i) l := by
  let f : Vector →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) i
  change f ((1/16:ℝ) • ∑ ε : MaxwellAveragedBlock.Cell 4, pathSum A l ε) = _
  rw [map_smul,map_sum,block_eq_average_pathSum]
  change (1/16:ℝ)*(∑ ε : MaxwellAveragedBlock.Cell 4, f (pathSum A l ε)) = _
  congr 1

lemma tangentMean_imaginary (A : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) :
    tangentMean (fun e => imaginary (A e)) l = imaginary (colorBlock A l) := by
  change (1/16:ℝ) • ∑ ε : MaxwellAveragedBlock.Cell 4, pathSum (fun e => imaginary (A e)) l ε =
    imaginary ((1/16:ℝ) • ∑ ε : MaxwellAveragedBlock.Cell 4, pathSum A l ε)
  rw [map_smul,map_sum]
  exact congrArg (fun q : ℍ => (1/16:ℝ) • q)
    (sum_congr rfl (fun ε _ => pathSum_map imaginary.toAddMonoidHom A l ε))

theorem hasDerivAt_mean_expChart (A : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) :
    HasDerivAt (fun t : ℝ => mean (fun e => expChart (t • A e)) l) (imaginary (colorBlock A l)) 0 := by
  have hd (e : Link 4 (doubleIndex n)) : HasDerivAt (fun t : ℝ => quaternion (expChart (t • A e)))
      (imaginary (A e)) 0 := by
    have hi : HasDerivAt (fun t : ℝ => t • imaginary (A e)) (imaginary (A e)) 0 := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const (imaginary (A e))
    have hexp : HasFDerivAt (NormedSpace.exp : ℍ → ℍ) (1 : ℍ →L[ℝ] ℍ)
        ((fun t : ℝ => t • imaginary (A e)) 0) := by
      simpa only [zero_smul] using hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := ℍ)
    have he := hexp.comp_hasDerivAt 0 hi
    convert! he using 1 <;>
      simp only [quaternion_expChart,map_smul] <;> funext t <;> rfl
  have hs (e : Link 4 (doubleIndex n)) : star (imaginary (A e)) = -imaginary (A e) := by
    change star (⟨0,A e 2,A e 1,A e 0⟩ : ℍ) = -(⟨0,A e 2,A e 1,A e 0⟩ : ℍ)
    apply Quaternion.ext <;> simp
  simpa only [tangentMean_imaginary] using hasDerivAt_mean
    (fun t e => expChart (t • A e)) (fun e => imaginary (A e)) (fun e => by simp) hd hs l

/-- The same coefficient controls all three Lie algebra colors. -/
theorem uniform_color_gap {α : ℝ} (hα : 0 < α) (A : Link 4 (doubleIndex n) → Vector) :
    MaxwellAveragedGap.gapRate α *
      (∑ i : Fin 3, (Metric.infDist (WithLp.toLp 2 (fun e => A e i))
        (gaugeSubspace n : Set (LinkSpace n)))^2) ≤
      (∑ i : Fin 3, curlEnergy (fun e => A e i)) +
        α*(∑ i : Fin 3, MaxwellAveragedGap.mass (fun l => colorBlock A l i)) := by
  simp_rw [colorBlock_apply]
  rw [mul_sum]
  calc
    _ ≤ ∑ i : Fin 3, (curlEnergy (fun e => A e i)+α*MaxwellAveragedGap.mass (MaxwellAveragedGap.block (fun e => A e i))) :=
      sum_le_sum fun i _ => MaxwellAveragedGap.uniform_conditional_gap hα (fun e => A e i)
    _ = _ := by rw [sum_add_distrib,← mul_sum]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLinearization
