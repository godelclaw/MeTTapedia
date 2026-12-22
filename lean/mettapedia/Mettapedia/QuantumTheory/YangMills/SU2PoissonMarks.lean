import Mettapedia.QuantumTheory.YangMills.SU2PoissonCycle

/-!
# Linear observations along an open auxiliary chain

Cut a time circle at its last step. A prescribed linear observable
at each vertex can then be transported back through the independent
frame changes to the first vertex inside an exponential lower bound.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2Poisson
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates
open CompactTransferGap.IntegralKernel

variable {ι : Type*} {r : ℝ} (A : ι → Frame)

abbrev Signal (ι : Type*) := (ι → ℍ) →ₗ[ℝ] ℝ

def point (x : Directions ι) : ι → ℍ := fun i => quaternion (x i)

def shift (A : ι → Frame) : (ι → ℍ) →ₗ[ℝ] (ι → ℍ) :=
  LinearMap.pi fun i => (A i).toLinearEquiv.toLinearMap.comp (LinearMap.proj i)

@[simp] theorem shift_apply (v : ι → ℍ) (i : ι) : shift A v i = A i (v i) := rfl

theorem continuous_point : Continuous (point (ι := ι)) :=
  continuous_pi fun i => continuous_quaternion.comp (continuous_apply i)

variable [Fintype ι]

private theorem contRight {X : Type*} [TopologicalSpace X] {k : X → X → ℝ}
    (h : Continuous fun p : X × X => k p.1 p.2) (x : X) : Continuous (k x) :=
  h.comp (continuous_const.prodMk continuous_id)

theorem joint_right (hr : 0 ≤ r) (hr' : r < 1) (x : Directions ι) :
    Continuous (joint r A x) :=
  contRight (k := joint r A) (continuous_joint A hr hr') x

private theorem projected (hr : 0 ≤ r) (hr' : r < 1) (x : Directions ι)
    (j : ι) (f : ℍ →ₗ[ℝ] ℝ) :
    (∫ y : Directions ι, joint r A x y * f (point y j)) =
      r * f (A j (point x j)) := by
  classical
  let g (i : ι) (y : SU2) := step r (A i) (x i) y * if i = j then f (quaternion y) else 1
  have he (y : Directions ι) : joint r A x y * f (point y j) = ∏ i, g i (y i) := by
    simp only [g,Finset.prod_mul_distrib,Finset.prod_ite_eq',joint,point,
      Finset.mem_univ,ite_true]
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : ι => SU2) g,
    Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · simpa only [g,ite_true,point] using moment (A j) hr hr' (x j) f
  · intro i _ hi
    simp [g,hi,integral_step _ hr hr']

theorem joint_moment (hr : 0 ≤ r) (hr' : r < 1) (x : Directions ι) (f : Signal ι) :
    (∫ y : Directions ι, joint r A x y * f (point y)) = r * f (shift A (point x)) := by
  classical
  let h (i : ι) := f.comp (LinearMap.single ℝ (fun _ : ι => ℍ) i)
  have he (v : ι → ℍ) : f v = ∑ i, h i (v i) := by
    change f v = ∑ i, f (Pi.single i (v i))
    rw [← map_sum,Finset.univ_sum_single]
  simp_rw [he,Finset.mul_sum,shift_apply]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => projected A hr hr' x i _
  · intro i _
    have hj : Continuous (fun y => joint r A x y) :=
      joint_right A hr hr' x
    exact integrable_continuous_fun volume (hj.mul
      ((h i).continuous_of_finiteDimensional.comp ((continuous_apply i).comp continuous_point)))

private theorem lower {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasureSpace X] [BorelSpace X] [IsProbabilityMeasure (volume : Measure X)]
    {k f g : X → ℝ} (hk : Continuous k) (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ x, 0 ≤ k x) (hm : ∫ x, k x = 1) (a : ℝ)
    (ha : ∫ x, k x * f x = a) (h : ∀ x, Real.exp (f x) ≤ g x) :
    Real.exp a ≤ ∫ x, k x * g x := by
  have he : Real.exp a =
      ∫ x, Real.exp a * ((k x * f x - k x * a) + k x) := by
    rw [integral_const_mul,integral_add (integrable_continuous_fun _ (by fun_prop))
      (integrable_continuous_fun _ hk), integral_sub (integrable_continuous_fun _ (by fun_prop))
      (integrable_continuous_fun _ (by fun_prop)),integral_mul_const,hm,ha]
    ring
  rw [he]
  refine integral_mono (integrable_continuous_fun _ (by fun_prop))
    (integrable_continuous_fun _ (hk.mul hg)) ?_
  intro x
  dsimp only
  rw [show Real.exp a * ((k x * f x - k x * a) + k x) =
    k x * (Real.exp a * ((f x-a)+1)) by ring]
  apply mul_le_mul_of_nonneg_left _ (hp x)
  apply le_trans _ (h x)
  apply le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f x-a)) (Real.exp_pos a).le)
  rw [← Real.exp_add,add_sub_cancel]

theorem joint_lower (hr : 0 ≤ r) (hr' : r < 1) (x : Directions ι) (f : Signal ι)
    {g : Directions ι → ℝ} (hg : Continuous g) (h : ∀ y, Real.exp (f (point y)) ≤ g y) :
    Real.exp (r * f (shift A (point x))) ≤ ∫ y, joint r A x y * g y :=
  lower (k := joint r A x) (f := fun y => f (point y))
    (joint_right A hr hr' x)
    (f.continuous_of_finiteDimensional.comp continuous_point)
    hg (fun y => (joint_pos A hr hr' x y).le) (joint_mass A hr hr' x) _
    (joint_moment A hr hr' x f) h

section Trace

variable {κ : Type*} (D : κ → ι → Frame) (f : κ → Signal ι) {s : κ → ℝ}
  (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, s i < 1)

omit [Fintype ι] in
def predict (s : κ → ℝ) : List κ → Signal ι
  | [] => 0
  | i::w => f i + s i • (predict s w).comp (shift (D i))

private def marked (i : κ) : C(Directions ι × Directions ι,ℝ) :=
  ⟨fun p => Real.exp (f i (point p.1)) * joint (s i) (D i) p.1 p.2,
    (((f i).continuous_of_finiteDimensional.comp continuous_point).comp continuous_fst).rexp.mul
      (continuous_joint _ (hs i) (hs' i))⟩

private theorem predict_lower {n : ℕ} (a : Fin (n+1) → κ) (ha : s (a (Fin.last n)) = 0)
    (x y : Directions ι) :
    Real.exp (predict D f s (List.ofFn a) (point x)) ≤
      wordKernel volume (marked D f hs hs') (List.ofFn a) (x,y) := by
  induction n generalizing x with
  | zero =>
    have hz : s (a 0) = 0 := ha
    rw [List.ofFn_succ,List.ofFn_zero,wordKernel]
    change _ ≤ Real.exp (f (a 0) (point x)) * joint (s (a 0)) (D (a 0)) x y
    simp [predict,hz]
  | succ n ih =>
    let b (i : Fin (n+1)) := a i.succ
    let H := wordKernel volume (marked D f hs hs') (List.ofFn b)
    have h : Real.exp (s (a 0) * predict D f s (List.ofFn b) (shift (D (a 0)) (point x))) ≤
        ∫ z, joint (s (a 0)) (D (a 0)) x z * H (z,y) :=
      joint_lower _ (hs _) (hs' _) x _ (g := fun z => H (z,y))
        (by fun_prop) (ih b ha)
    rw [List.ofFn_succ,word_cons volume _ _ (by simp),predict,
      LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul,Real.exp_add]
    change _ ≤ ∫ z, Real.exp (f (a 0) (point x)) * joint (s (a 0)) (D (a 0)) x z * H (z,y)
    simp_rw [mul_assoc, integral_const_mul]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

omit [Fintype ι] in
theorem predict_eq {n : ℕ} (a : Fin (n+1) → κ) (u : Fin (n+1) → ι → ℍ)
    (hu : ∀ i : Fin n,
      u i.succ = s (a i.castSucc) • shift (D (a i.castSucc)) (u i.castSucc)) :
    predict D f s (List.ofFn a) (u 0) = ∑ i, f (a i) (u i) := by
  induction n with
  | zero => simp [List.ofFn_succ,predict]
  | succ n ih =>
    rw [List.ofFn_succ,predict,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      ← map_smul,Fin.sum_univ_succ]
    have he : u (Fin.succ 0) = s (a 0) • shift (D (a 0)) (u 0) := hu 0
    rw [← he]
    exact congrArg (f (a 0) (u 0) + ·) (ih (fun i => a i.succ) (fun i => u i.succ)
      (fun i => hu i.succ))

end Trace
section Open

variable {N : ℕ} [NeZero N] (D : ZMod N → ι → Frame)

def cut (r : ℝ) (i : ZMod N) : ℝ := if i.val + 1 = N then 0 else r

omit [NeZero N] in
theorem cut_nonneg (hr : 0 ≤ r) (i : ZMod N) : 0 ≤ cut r i := by
  unfold cut
  split <;> simp [hr]

omit [NeZero N] in
theorem cut_le (hr : 0 ≤ r) (i : ZMod N) : cut r i ≤ r := by
  unfold cut
  split <;> simp [hr]

omit [NeZero N] in
theorem cut_lt (hr' : r < 1) (i : ZMod N) : cut r i < 1 := by
  unfold cut
  split <;> simp [hr']

def flow : ℕ → ι → Frame
  | 0 => fun _ => LinearIsometryEquiv.refl ℝ ℍ
  | j+1 => fun k => (flow j k).trans (D j k)

open StrongCouplingTransferGap.CyclicMatrix (residueEquiv)

/-- Omit the closing transition. All the intermediate changes of
frame contribute in order to the conditional linear observation. -/
theorem open_lower (hr : 0 ≤ r) (hr' : r < 1) (f : ZMod N → Signal ι) :
    (∫ x : Directions ι, Real.exp (∑ i : ZMod N, r^i.val * f i (shift (flow D i.val) (point x)))) ≤
      ∫ v : ZMod N → Directions ι, Real.exp (∑ i, f i (point (v i))) *
        ∏ i, joint (cut r i) (D i) (v i) (v (i+1)) := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    let e := residueEquiv (n+1)
    let K := marked D f (cut_nonneg hr) (cut_lt hr')
    let w := List.ofFn e
    have hc (i : Fin (n+1)) : (e i).val = i.val := ZMod.val_natCast_of_lt i.isLt
    have hz : cut r (e (Fin.last n)) = 0 := by simp [cut,hc]
    have he (x : Directions ι) :
        (∑ i : ZMod (n+1), r^i.val * f i (shift (flow D i.val) (point x))) =
        predict D f (cut r) w (point x) := by
      let u (i : Fin (n+1)) := r^i.val • shift (flow D i.val) (point x)
      have hu (i : Fin n) : u i.succ =
          cut r (e i.castSucc) • shift (D (e i.castSucc)) (u i.castSucc) := by
        have hn : i.val + 1 ≠ n + 1 := by omega
        simp only [u,cut,hc,Fin.val_castSucc,Fin.val_succ,hn,ite_false,pow_succ',
          mul_smul,map_smul]
        rfl
      have h0 : u 0 = point x := by simp only [u,Fin.val_zero,pow_zero,one_smul]; rfl
      rw [← e.sum_comp,show predict D f (cut r) w (point x) = ∑ i, f (e i) (u i) from
        h0 ▸ predict_eq D f e u hu]
      simp only [u,hc,map_smul,smul_eq_mul]
    have he' (v : ZMod (n+1) → Directions ι) :
        (Real.exp (∑ i, f i (point (v i))) * ∏ i, joint (cut r i) (D i) (v i) (v (i+1))) =
          ∏ i, K (id i) (v i,v (i+1)) := by
      rw [Real.exp_sum,←Finset.prod_mul_distrib]
      rfl
    simp_rw [he,he']
    change _ ≤ ∫ v, ∏ i, K (id i) (v i,v (i+1)) ∂Measure.pi (fun _ => volume)
    rw [integral_word K volume id]
    change _ ≤ ∫ x, wordKernel volume K w (x,x)
    exact integral_mono (integrable_continuous_fun volume
      (((predict D f (cut r) w).continuous_of_finiteDimensional.comp continuous_point).rexp))
      (integrable_continuous_fun volume (by fun_prop))
      (fun x => predict_lower D f (cut_nonneg hr) (cut_lt hr') e hz x x)

end Open
end Mettapedia.QuantumTheory.YangMills.SU2Poisson
