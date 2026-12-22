import Mettapedia.Analysis.PositiveKernel
import Mettapedia.QuantumTheory.YangMills.TransferProduct
import Mettapedia.QuantumTheory.YangMills.TransferSeam

/-!
# Monotonicity of the even transfer integrals

The reflection argument with a linear charge per letter gives an
arithmetic mean bound for mixed cycles. Test it with a single changed
kernel. Its difference against the remaining odd power has nonnegative
integral by the Schur product theorem.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Mettapedia.Analysis Mettapedia.Analysis.CyclicReflection

namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel

variable {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsProbabilityMeasure μ]

private theorem uniform_power (K : ι → C(X × X,ℝ)) (i : ι) (n : ℕ) :
    wordKernel μ K (List.replicate (n+1) i) = kernelPower μ (K i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,word_cons μ K i (by simp),ih]
    rfl

private theorem same_letter (i : ι) (n : ℕ) :
    alternating id i n ++ mirror id (alternating id i n) = List.replicate (2*n) i := by
  rw [alternating_cycle (fun _ => rfl)]
  have he (k : ℕ) : alternating id i k = List.replicate k i := by
    induction k <;> simp [alternating,List.replicate_succ, *]
  exact he _

/-- Arithmetic mean comparison for arbitrary symmetric letters. -/
theorem symmetric_cycle_mean [Fintype ι] (K : ι → C(X × X,ℝ))
    (hs : ∀ i x y, K i (x,y) = K i (y,x)) (n : ℕ) (w : List ι)
    (hw : w.length = 2*(n+1)) :
    (↑(2*(n+1)) : ℝ) * cycleWord μ K w ≤
      (w.map (fun i => diagonal μ (kernelPower μ (K i) (2*n+1)))).sum := by
  let c (i : ι) := diagonal μ (kernelPower μ (K i) (2*n+1))
  let r : ℝ := ↑(2*(n+1) : ℕ)
  let F (u : List ι) := r * cycleWord μ K u - (u.map c).sum
  have hc (a b : List ι) : F (a++b) = F (b++a) := by
    simp only [F,cycle_comm μ K a,List.map_append,List.sum_append,add_comm]
  have hk (i : ι) : K (id i) = flipKernel (K i) := by ext ⟨x,y⟩; exact hs i x y
  have hr (a : List ι) : ((mirror id a).map c).sum = (a.map c).sum := by
    simp [mirror,List.map_reverse]
  have hf (a b : List ι) (ha : a.length = n+1) (hb : b.length = n+1) :
      2 * F (a++b) ≤ F (a ++ mirror id a) + F (mirror id b ++ b) := by
    have hna : a ≠ [] := fun h => by simp [h] at ha
    have hnb : b ≠ [] := fun h => by simp [h] at hb
    have hma : mirror id a ≠ [] := by simpa [mirror] using hna
    have hmb : mirror id b ≠ [] := by simpa [mirror] using hnb
    simp only [F,List.map_append,List.sum_append,hr,cycleWord]
    rw [word_append μ K hna hnb,word_append μ K hna hma,word_append μ K hmb hnb,
      word_mirror μ hk,word_mirror μ hk]
    linarith only [mul_le_mul_of_nonneg_left
      (diagonal_pair μ (wordKernel μ K a) (wordKernel μ K b)) (show 0 ≤ r by dsimp [r]; positivity)]
  obtain ⟨i,hi⟩ := Mettapedia.Analysis.CyclicReflection.maximum (τ := id)
    (fun _ => rfl) hc hf (by omega) w hw
  rw [same_letter] at hi
  have hz : F (List.replicate (2*(n+1)) i) = 0 := by
    unfold F cycleWord
    rw [List.map_replicate,List.sum_replicate,nsmul_eq_mul]
    unfold r
    rw [show 2*(n+1)=2*n+1+1 by omega,uniform_power]
    exact sub_self _
  rw [hz] at hi
  exact sub_nonpos.mp hi

theorem positive_odd_power (A : C(X × X,ℝ))
    (ha : PositiveKernel (fun x y => A (x,y))) (n : ℕ) :
    PositiveKernel (fun x y => kernelPower μ A (2*n) (x,y)) := by
  cases n with
  | zero => exact ha
  | succ n =>
    let P := kernelPower μ A n
    let G (p q : X × X) := P p * P q * A (p.2,q.2)
    have hg : PositiveKernel G :=
      (PositiveKernel.outer P).mul (ha.pull Prod.snd)
    have hc (x y : X) : Continuous (fun p : X × X => G (x,p.1) (y,p.2)) := by
      unfold G
      fun_prop
    have he (x y) : (∫ p, G (x,p.1) (y,p.2) ∂μ.prod μ) =
        kernelPower μ A (2*(n+1)) (x,y) := by
      rw [integral_prod _ (integrable_continuous_fun _ (hc x y)),
        show 2*(n+1)=n+1+(n+1) by omega, ← convolution_power]
      change _ = ∫ z, P (x,z) * kernelPower μ A (n+1) (z,y) ∂μ
      simp only [kernelPower_succ,←integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun v => ?_))
      dsimp only [G,P]
      rw [kernelPower_symmetric μ A ha.symm n y v]
      ring
    have hh := hg.average μ hc
    simp_rw [he] at hh
    exact hh

theorem diagonal_mono_even (A B : C(X × X,ℝ)) (ha : PositiveKernel (fun x y => A (x,y)))
    (hab : PositiveKernel (fun x y => B (x,y)-A (x,y))) (n : ℕ) :
    diagonal μ (kernelPower μ A (2*n+1)) ≤ diagonal μ (kernelPower μ B (2*n+1)) := by
  let P := kernelPower μ A (2*n)
  have he (D : C(X × X,ℝ)) : diagonal μ (convolution μ D P) =
      ∫ p, D p * P p ∂μ.prod μ := by
    rw [integral_prod _ (integrable_continuous_fun _ (by fun_prop))]
    change (∫ x, ∫ y, D (x,y) * P (y,x) ∂μ ∂μ) = _
    refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
    exact congrArg (D (x,y) * ·) (kernelPower_symmetric μ A ha.symm (2*n) y x)
  have hp : PositiveKernel (fun x y => P (x,y)) := positive_odd_power μ A ha n
  have hi : diagonal μ (convolution μ A P) ≤ diagonal μ (convolution μ B P) := by
    rw [he,he,← sub_nonneg,← integral_sub (integrable_continuous_fun _ (by fun_prop))
      (integrable_continuous_fun _ (by fun_prop))]
    simp_rw [←sub_mul]
    exact (hab.mul hp).integral_nonneg μ (by unfold Function.uncurry; fun_prop)
  let K (i : Bool) := if i then B else A
  have hs (i : Bool) (x y : X) : K i (x,y) = K i (y,x) := by
    cases i
    · exact ha.symm x y
    · change B (x,y) = B (y,x)
      linarith only [hab.symm x y, ha.symm x y]
  have hw := symmetric_cycle_mean μ K hs n (true :: List.replicate (2*n+1) false)
    (by simp; omega)
  rw [cycleWord,word_cons μ K _ (by simp),uniform_power,List.map_cons,List.sum_cons,
    List.map_replicate,List.sum_replicate,nsmul_eq_mul] at hw
  change diagonal μ (kernelPower μ A (2*n+1)) ≤ diagonal μ (convolution μ B P) at hi
  simp only [K,↓reduceIte,Bool.false_eq_true,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat] at hw
  unfold P at hi
  linarith only [hw,hi,mul_le_mul_of_nonneg_left hi (show 0 ≤ (2:ℝ)*n by positivity)]

/-- Each kernel on the time circle can be smaller than the reference
in the positive semidefinite order. This does not require the kernels
to commute or to be ordered pointwise. -/
theorem integral_of_order {N : ℕ} [NeZero N] (hN : Even N) (P : ZMod N → C(X × X,ℝ))
    (A : C(X × X,ℝ))
    (hp : ∀ i, PositiveKernel (fun x y => P i (x,y)))
    (ha : ∀ i, PositiveKernel (fun x y => A (x,y)-P i (x,y))) :
    (∫ U : ZMod N → X, ∏ i, P i (U i,U (i+1)) ∂Measure.pi (fun _ => μ)) ≤
      ∫ U : ZMod N → X, ∏ i, A (U i,U (i+1)) ∂Measure.pi (fun _ => μ) := by
  obtain ⟨k,hk⟩ := hN
  let n := k-1
  have hn : N = 2*(n+1) := by have := NeZero.ne N; unfold n; omega
  obtain ⟨t,ht⟩ := integral_reflect μ P hn
  have hf : flipKernel (P t) = P t := by ext ⟨x,y⟩; exact (hp t).symm y x
  rw [hf,repeated_pair] at ht
  rw [integral_pair μ A hn,repeated_pair]
  exact ht.trans (diagonal_mono_even μ (P t) A (hp t) (ha t) n)

end Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel
