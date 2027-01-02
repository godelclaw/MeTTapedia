import Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates
import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedBlock

/-!
# Common-endpoint paths for full-cell SU(2) averaging

Each translated two-link path has a coordinate-ordered connector from its
coarse anchor and the reversed translated connector at its coarse endpoint.
The arithmetic mean is a quaternion; it need not be a group element.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Quaternion Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedPaths
open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open MaxwellAveragedBlock

variable {n : ℕ} {E : Type*} [Group E]

def endpoint (x : Site 4 n) : List (Fin 4) → Site 4 n
  | [] => x
  | μ::ds => endpoint (x+step μ) ds

def walk (U : Link 4 n → E) (x : Site 4 n) : List (Fin 4) → E
  | [] => 1
  | μ::ds => U (x,μ) * walk U (x+step μ) ds

theorem endpoint_eq (x : Site 4 n) (ds : List (Fin 4)) :
    endpoint x ds = x + (ds.map step).sum := by
  induction ds generalizing x with
  | nil => simp [endpoint]
  | cons μ ds ih => simp only [endpoint,ih,List.map_cons,List.sum_cons]; abel

theorem walk_gauge (g : Site 4 n → E) (U : Link 4 n → E) (x : Site 4 n) (ds : List (Fin 4)) :
    walk (WilsonDyadicGeometry.gaugeAct g U) x ds = g x * walk U x ds * (g (endpoint x ds))⁻¹ := by
  induction ds generalizing x with
  | nil => simp [walk,endpoint]
  | cons μ ds ih =>
    simp only [walk,endpoint,ih,WilsonDyadicGeometry.gaugeAct]
    group

/-- Coordinate order is fixed and retained in the noncommutative product. -/
def directions (ε : Cell 4) : List (Fin 4) :=
  (if ε 0 = 1 then [0] else []) ++ (if ε 1 = 1 then [1] else []) ++
    (if ε 2 = 1 then [2] else []) ++ (if ε 3 = 1 then [3] else [])

lemma directions_sum (ε : Cell 4) :
    ((directions ε).map (step (n := doubleIndex n))).sum = cellOffset ε := by
  have hi (i : Fin 4) :
      (if ε i = 1 then (1 : ZMod (doubleIndex n+3)) else 0) = ((ε i).val : ZMod (doubleIndex n+3)) := by
    generalize ε i = a
    fin_cases a <;> norm_num
  simp only [directions,List.map_append,List.sum_append]
  have hf (i : Fin 4) :
      ((if ε i = 1 then [i] else []).map (step (n := doubleIndex n))).sum =
        if ε i=1 then step i else 0 := by split_ifs <;> simp
  simp_rw [hf]
  have happly (j i : Fin 4) :
      (if ε j=1 then (step (n := doubleIndex n) j) else 0) i =
        if ε j=1 then step j i else 0 := by split_ifs <;> rfl
  funext i
  simp only [Pi.add_apply, happly]
  fin_cases i
  · simpa [cellOffset,step] using hi 0
  · simpa [cellOffset,step] using hi 1
  · simpa [cellOffset,step] using hi 2
  · simpa [cellOffset,step] using hi 3

theorem endpoint_directions (x : Site 4 n) (ε : Cell 4) :
    endpoint (doubleSite x) (directions ε) = cellPoint x ε := by
  rw [endpoint_eq,directions_sum]
  rfl

def connector (U : Link 4 (doubleIndex n) → E) (x : Site 4 n) (ε : Cell 4) : E :=
  walk U (doubleSite x) (directions ε)

theorem connector_gauge (g : Site 4 (doubleIndex n) → E)
    (U : Link 4 (doubleIndex n) → E) (x : Site 4 n) (ε : Cell 4) :
    connector (WilsonDyadicGeometry.gaugeAct g U) x ε =
      g (doubleSite x) * connector U x ε * (g (cellPoint x ε))⁻¹ := by
  rw [connector,walk_gauge,endpoint_directions]
  rfl

/-- The connector at a coarse site is shared by every outgoing direction. -/
def path (U : Link 4 (doubleIndex n) → E) (l : Link 4 n) (ε : Cell 4) : E :=
  connector U l.1 ε * U (cellPoint l.1 ε,l.2) * U (cellPoint l.1 ε+step l.2,l.2) *
    (connector U (l.1+step l.2) ε)⁻¹

theorem path_gauge (g : Site 4 (doubleIndex n) → E) (U : Link 4 (doubleIndex n) → E)
    (l : Link 4 n) (ε : Cell 4) :
    path (WilsonDyadicGeometry.gaugeAct g U) l ε =
      g (doubleSite l.1) * path U l ε * (g (doubleSite (l.1+step l.2)))⁻¹ := by
  simp only [path,connector_gauge,WilsonDyadicGeometry.gaugeAct,cellPoint_step]
  group

@[fun_prop] theorem continuous_walk (x : Site 4 n) (ds : List (Fin 4)) :
    Continuous (fun U : Link 4 n → SU2 => walk U x ds) := by
  induction ds generalizing x with
  | nil => exact continuous_const
  | cons μ ds ih => exact (continuous_apply (x,μ)).mul (ih (x+step μ))

@[fun_prop] theorem continuous_connector (x : Site 4 n) (ε : Cell 4) :
    Continuous (fun U : Link 4 (doubleIndex n) → SU2 => connector U x ε) :=
  continuous_walk _ _

@[fun_prop] theorem continuous_path (l : Link 4 n) (ε : Cell 4) :
    Continuous (fun U : Link 4 (doubleIndex n) → SU2 => path U l ε) := by
  unfold path
  fun_prop

def mean (U : Link 4 (doubleIndex n) → SU2) (l : Link 4 n) : ℍ :=
  (1/16:ℝ) • ∑ ε : Cell 4, quaternion (path U l ε)

@[fun_prop] theorem continuous_mean (l : Link 4 n) :
    Continuous (fun U : Link 4 (doubleIndex n) → SU2 => mean U l) := by
  unfold mean
  have hc (ε : Cell 4) : Continuous (fun U : Link 4 (doubleIndex n) → SU2 =>
      quaternion (path U l ε)) := by
    have h := continuous_quaternion.comp (continuous_path l ε)
    exact h
  have hs := continuous_finsetSum (Finset.univ : Finset (Cell 4)) fun ε _ => hc ε
  have h := hs.const_smul (1/16 : ℝ)
  exact h

theorem norm_mean_le (U : Link 4 (doubleIndex n) → SU2) (l : Link 4 n) : ‖mean U l‖ ≤ 1 := by
  calc
    _ = (1/16:ℝ) * ‖∑ ε : Cell 4, quaternion (path U l ε)‖ := by
      rw [mean,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
    _ ≤ (1/16:ℝ) * ∑ ε : Cell 4, ‖quaternion (path U l ε)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ = 1 := by simp [Cell]

theorem mean_gauge (g : Site 4 (doubleIndex n) → SU2) (U : Link 4 (doubleIndex n) → SU2)
    (l : Link 4 n) :
    mean (WilsonDyadicGeometry.gaugeAct g U) l =
      quaternion (g (doubleSite l.1)) * mean U l * quaternion (g (doubleSite (l.1+step l.2)))⁻¹ := by
  simp only [mean,path_gauge,quaternion_mul,quaternion_inv,
    mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedPaths
