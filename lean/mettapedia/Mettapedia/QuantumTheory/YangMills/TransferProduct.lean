import Mettapedia.QuantumTheory.YangMills.TransferReflection

/-!
# Reflection of the periodic product integral

Identify a cyclic word with the product-measure integral on a time
circle. Every slice can have a different transition kernel and each
end of each transition can be independently reparametrized.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel

open StrongCouplingTransferGap.CyclicMatrix (residueEquiv)
open ProductMeasure (integral_cons)

variable {X ι : Type*} [TopologicalSpace X] (K : ι → C(X × X,ℝ))

def pathWeight {n : ℕ} (a : Fin n → ι) (u : Fin n → X) (y : X) :=
  ∏ i : Fin n, K (a i) (u i, Fin.snoc (α := fun _ => X) u y i.succ)

private theorem path_cons {n : ℕ} (a : Fin (n+1) → ι) (x : X) (u : Fin n → X) (y : X) :
    pathWeight K a (Fin.cons x u) y = K (a 0) (x, Fin.snoc (α := fun _ => X) u y 0) *
        pathWeight K (fun i => a i.succ) u y := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  simp only [← Fin.cons_snoc_eq_snoc_cons,Fin.cons_zero,Fin.cons_succ]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
   (μ : Measure X) [IsProbabilityMeasure μ]

theorem path_integral (n : ℕ) (a : Fin (n+1) → ι) (x y : X) :
    (∫ u : Fin n → X, pathWeight K a (Fin.cons x u) y ∂Measure.pi (fun _ => μ)) =
      wordKernel μ K (List.ofFn a) (x,y) := by
  induction n generalizing x with
  | zero =>
    have he (u : Fin 0 → X) : pathWeight K a (Fin.cons x u) y = K (a 0) (x,y) := by
      unfold pathWeight
      rw [Fin.prod_univ_one]
      rfl
    simp only [he,integral_const,probReal_univ,one_smul,List.ofFn_succ,List.ofFn_zero,wordKernel]
  | succ n ih =>
    rw [integral_cons μ _ (by unfold pathWeight; fun_prop)]
    simp only [path_cons K a, ← Fin.cons_snoc_eq_snoc_cons, Fin.cons_zero]
    simp_rw [integral_const_mul,ih]
    conv_rhs => rw [List.ofFn_succ]
    rw [word_cons μ K (a 0) (by simp)]
    rfl

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem path_periodic {N : ℕ} [NeZero N] (U : ZMod N → X) (a : ZMod N → ι) :
    (∏ t, K (a t) (U t,U (t+1))) =
      pathWeight K (a ∘ residueEquiv N) (U ∘ residueEquiv N) (U 0) := by
  rw [← Equiv.prod_comp (residueEquiv N)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  by_cases h : i.val + 1 < N
  · have he : i.succ = (⟨i.val + 1, h⟩ : Fin N).castSucc := rfl
    rw [he, Fin.snoc_castSucc]
    simp [residueEquiv]
  · have hv : i.val + 1 = N := by omega
    have he : i.succ = Fin.last N := Fin.ext hv
    rw [he, Fin.snoc_last]
    simp [residueEquiv,← Nat.cast_add_one,hv]

theorem integral_word {N : ℕ} [NeZero N] (a : ZMod N → ι) :
    (∫ U : ZMod N → X, ∏ t, K (a t) (U t,U (t+1)) ∂Measure.pi (fun _ => μ)) =
        cycleWord μ K (List.ofFn (a ∘ residueEquiv N)) := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    let e := residueEquiv (n+1)
    let f := MeasurableEquiv.piCongrLeft (fun _ => X) e
    have he (u : Fin (n+1) → X) :
        (∏ t, K (a t) (f u t, f u (t+1))) = pathWeight K (a ∘ e) u (u 0) := by
      have hh : f u ∘ e = u := funext fun i =>
        MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => X) u i
      have hz : f u 0 = u 0 := congrFun hh 0
      rw [path_periodic,hz]
      exact congrArg (fun v => pathWeight K (a ∘ e) v (u 0)) hh
    rw [← (measurePreserving_piCongrLeft (fun _ => μ) e).integral_comp'
      (fun U => ∏ t, K (a t) (U t,U (t+1)))]
    change (∫ u, ∏ t, K (a t) (f u t, f u (t+1)) ∂Measure.pi (fun _ => μ)) = _
    simp_rw [he]
    rw [integral_cons μ _ (by unfold pathWeight; fun_prop)]
    simp only [Fin.cons_zero,path_integral]
    rfl

theorem uniform_word (A : C(X × X,ℝ)) (n : ℕ) {j : Type*} (w : List j)
    (hw : w.length = n+1) :
    wordKernel μ (fun _ => A) w = kernelPower μ A n := by
  induction n generalizing w with
  | zero =>
    match w with
    | [] => contradiction
    | [_] => rfl
    | _::_::_ => simp at hw
  | succ n ih =>
    cases w with
    | nil => contradiction
    | cons i w =>
      simp only [List.length_cons, Nat.succ.injEq] at hw
      rw [word_cons μ _ i (by intro h; simp [h] at hw),ih _ hw]
      rfl

theorem repeated_pair (A : C(X × X,ℝ)) (n : ℕ) :
    kernelPower μ (convolution μ A A) n = kernelPower μ A (2*n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [kernelPower,ih,convolution_assoc,show 2*(n+1)+1=2*n+1+1+1 by omega]
    rfl

theorem integral_pair {N : ℕ} [NeZero N] (A : C(X × X,ℝ))
    {n : ℕ} (hN : N = 2*(n+1)) :
    (∫ U : ZMod N → X, ∏ t, A (U t,U (t+1)) ∂Measure.pi (fun _ => μ)) =
      diagonal μ (kernelPower μ (convolution μ A A) n) := by
  have hh := integral_word (fun _ : Unit => A) μ (fun _ : ZMod N => ())
  rw [cycleWord,uniform_word μ _ (2*n+1) _ (by rw [List.length_ofFn]; omega)] at hh
  rw [repeated_pair]
  exact hh

/-- An inhomogeneous transfer circle, with normalized product
reference measure at the slices and no positivity requirement. -/
theorem integral_reflect {N : ℕ} [NeZero N] (P : ZMod N → C(X × X,ℝ))
    {n : ℕ} (hN : N = 2*(n+1)) :
    ∃ t, (∫ U : ZMod N → X, ∏ i, P i (U i,U (i+1)) ∂Measure.pi (fun _ => μ)) ≤
      diagonal μ (kernelPower μ (convolution μ (P t) (flipKernel (P t))) n) := by
  have hw := integral_word P μ (id : ZMod N → ZMod N)
  obtain ⟨i,hi⟩ := cycle_bound μ P n (List.ofFn ((id : ZMod N → ZMod N) ∘ residueEquiv N))
    (by rwa [List.length_ofFn])
  exact ⟨i,hw.le.trans hi⟩

theorem integral_of_changes {N : ℕ} [NeZero N] (P : ZMod N → C(X × X,ℝ))
    (A : C(X × X,ℝ)) (hs : ∀ x y, A (x,y) = A (y,x))
    (f g : ZMod N → X → X)
    (hf : ∀ i, MeasurePreserving (f i) μ μ) (hg : ∀ i, MeasurePreserving (g i) μ μ)
    (he : ∀ i x y, P i (x,y) = A (f i x,g i y))
    {n : ℕ} (hN : N = 2*(n+1)) :
    (∫ U : ZMod N → X, ∏ i, P i (U i,U (i+1)) ∂Measure.pi (fun _ => μ)) ≤
      ∫ U : ZMod N → X, ∏ i, A (U i,U (i+1)) ∂Measure.pi (fun _ => μ) := by
  rw [integral_pair μ A hN]
  have hw := integral_word P μ (id : ZMod N → ZMod N)
  exact hw.le.trans
    (cycle_of_changes μ A hs P f g hf hg he n _ (by rwa [List.length_ofFn]))

end Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel
