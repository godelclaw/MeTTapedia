import Mettapedia.QuantumTheory.YangMills.CompactTransferGap
import Mettapedia.Analysis.CyclicReflection

/-!
# Reflection comparison for varying transfer kernels

A real cyclic integral of even length is bounded by the largest
alternating integral of an individual kernel and its transpose.
The proof cuts the cycle into two open integral kernels. Both
arguments of a kernel may subsequently undergo separate changes
of variables preserving the slice measure.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Mettapedia.Analysis.CyclicReflection

namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel

variable {X ι : Type*} [TopologicalSpace X]

def flipKernel (A : C(X × X, ℝ)) : C(X × X, ℝ) :=
  ⟨fun p => A (p.2,p.1), by fun_prop⟩

@[simp] theorem flip_apply (A : C(X × X,ℝ)) (x y : X) :
    flipKernel A (x,y) = A (y,x) := rfl

@[simp] theorem flip_twice (A : C(X × X,ℝ)) : flipKernel (flipKernel A) = A := rfl

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ]

theorem flip_convolution (A B : C(X × X, ℝ)) :
    flipKernel (convolution μ A B) = convolution μ (flipKernel B) (flipKernel A) := by
  ext ⟨x,y⟩
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm (A (y,z)) (B (z,x)))

theorem convolution_assoc (A B D : C(X × X,ℝ)) :
    convolution μ (convolution μ A B) D = convolution μ A (convolution μ B D) := by
  ext ⟨x,y⟩
  change (∫ z, (∫ u, A (x,u) * B (u,z) ∂μ) * D (z,y) ∂μ) =
    ∫ u, A (x,u) * (∫ z, B (u,z) * D (z,y) ∂μ) ∂μ
  simp_rw [← integral_mul_const,← integral_const_mul, mul_assoc]
  exact integral_integral_swap (integrable_continuous_fun (μ.prod μ)
    (f := fun z => A (x,z.2) * (B (z.2,z.1) * D (z.1,y))) (by fun_prop))

def diagonal (A : C(X × X,ℝ)) : ℝ := ∫ x, A (x,x) ∂μ

theorem diagonal_comm (A B : C(X × X,ℝ)) :
    diagonal μ (convolution μ A B) = diagonal μ (convolution μ B A) := by
  change (∫ x, ∫ y, A (x,y) * B (y,x) ∂μ ∂μ) = ∫ y, ∫ x, B (y,x) * A (x,y) ∂μ ∂μ
  rw [integral_integral_swap (integrable_continuous_fun (μ.prod μ)
    (f := fun z => A (z.1,z.2) * B (z.2,z.1)) (by fun_prop))]
  simp_rw [mul_comm (A _)]

theorem diagonal_pair (A B : C(X × X,ℝ)) :
    2 * diagonal μ (convolution μ A B) ≤
      diagonal μ (convolution μ A (flipKernel A)) +
      diagonal μ (convolution μ (flipKernel B) B) := by
  have he (K L : C(X × X,ℝ)) :
      diagonal μ (convolution μ K L) = ∫ z, K z * flipKernel L z ∂μ.prod μ :=
    (integral_prod (fun z => K z * flipKernel L z) (integrable_continuous_fun (μ.prod μ)
      (by fun_prop))).symm
  simp_rw [he,flip_twice]
  rw [← integral_const_mul,← integral_add (integrable_continuous_fun _ (by fun_prop))
    (integrable_continuous_fun _ (by fun_prop))]
  apply integral_mono (integrable_continuous_fun _ (by fun_prop))
    (integrable_continuous_fun _ (by fun_prop))
  intro z
  dsimp only
  nlinarith only [sq_nonneg (A z - flipKernel B z)]

variable (K : ι → C(X × X,ℝ))

/-- The empty list receives value zero. Composition is only used
on nonempty arcs. -/
def wordKernel : List ι → C(X × X,ℝ)
  | [] => 0
  | [i] => K i
  | i::j::w => convolution μ (K i) (wordKernel (j::w))

theorem word_cons (i : ι) {w : List ι} (hw : w ≠ []) :
    wordKernel μ K (i::w) = convolution μ (K i) (wordKernel μ K w) := by
  cases w with
  | nil => contradiction
  | cons => rfl

theorem word_append {a b : List ι} (ha : a ≠ []) (hb : b ≠ []) :
    wordKernel μ K (a++b) = convolution μ (wordKernel μ K a) (wordKernel μ K b) := by
  induction a with
  | nil => contradiction
  | cons i w ih =>
    cases w with
    | nil => exact word_cons μ K i hb
    | cons j u =>
      rw [List.cons_append,word_cons μ K i (by simp),ih (by simp),word_cons μ K i (by simp),
        convolution_assoc]

def cycleWord (w : List ι) : ℝ := diagonal μ (wordKernel μ K w)

theorem cycle_comm (a b : List ι) : cycleWord μ K (a++b) = cycleWord μ K (b++a) := by
  by_cases ha : a = []
  · simp [ha]
  by_cases hb : b = []
  · simp [hb]
  rw [cycleWord,cycleWord,word_append μ K ha hb,word_append μ K hb ha,diagonal_comm]


variable {K} {τ : ι → ι}

theorem word_mirror (hk : ∀ i, K (τ i) = flipKernel (K i)) (w : List ι) :
    wordKernel μ K (mirror τ w) = flipKernel (wordKernel μ K w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [mirror_cons]
    by_cases hw : w = []
    · subst w
      exact hk i
    have hm : mirror τ w ≠ [] := by simpa [mirror] using hw
    rw [word_append μ K hm (List.cons_ne_nil _ _),ih,word_cons μ K i hw,
      flip_convolution,wordKernel,hk]

theorem alternating_power (ht : Function.Involutive τ) (hk : ∀ i, K (τ i) = flipKernel (K i))
    (i : ι) (n : ℕ) :
    wordKernel μ K (alternating τ i (2*(n+1))) =
      kernelPower μ (convolution μ (K i) (flipKernel (K i))) n := by
  induction n with
  | zero =>
    change convolution μ (K i) (K (τ i)) = _
    rw [hk]
    rfl
  | succ n ih =>
    have he : alternating τ i (2*(n+1+1)) = [i,τ i] ++ alternating τ i (2*(n+1)) := by
      rw [show 2*(n+1+1) = 2*(n+1)+1+1 by omega, alternating, alternating,ht i]
      rfl
    have hn : alternating τ i (2*(n+1)) ≠ [] := by
      intro h
      have hh := length_alternating τ i (2*(n+1))
      rw [h] at hh
      simp at hh
    rw [he,word_append μ K (by simp) hn,ih,wordKernel,wordKernel,hk]
    rfl

/-- All mixed cycles are controlled by the individual even moments,
including when neither the word nor its letters are symmetric. -/
theorem cycle_reflect [Fintype ι] (ht : Function.Involutive τ)
    (hk : ∀ i, K (τ i) = flipKernel (K i))
    (n : ℕ) (w : List ι) (hw : w.length = 2*(n+1)) :
    ∃ i, cycleWord μ K w ≤ diagonal μ
      (kernelPower μ (convolution μ (K i) (flipKernel (K i))) n) := by
  have hf (a b : List ι) (ha : a.length = n+1) (hb : b.length = n+1) :
      2 * cycleWord μ K (a++b) ≤ cycleWord μ K (a ++ mirror τ a) +
        cycleWord μ K (mirror τ b ++ b) := by
    have hna : a ≠ [] := fun h => by simp [h] at ha
    have hnb : b ≠ [] := fun h => by simp [h] at hb
    have hma : mirror τ a ≠ [] := by simpa [mirror] using hna
    have hmb : mirror τ b ≠ [] := by simpa [mirror] using hnb
    unfold cycleWord
    rw [word_append μ K hna hnb,word_append μ K hna hma,word_append μ K hmb hnb,
      word_mirror μ hk,word_mirror μ hk]
    exact diagonal_pair ..
  obtain ⟨i,hi⟩ := Mettapedia.Analysis.CyclicReflection.maximum ht (cycle_comm μ K)
    hf (by omega) w hw
  rw [alternating_cycle ht] at hi
  refine ⟨i,hi.trans_eq ?_⟩
  rw [cycleWord,alternating_power μ ht hk]


/-- The diagonal of the integrated alternating kernel is unaffected
by separate measure-preserving changes at either end of each copy. -/
theorem alternating_change {A B : C(X × X,ℝ)} {f g : X → X}
    (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (he : ∀ x y, B (x,y) = A (f x,g y)) (n : ℕ) :
    diagonal μ (kernelPower μ (convolution μ B (flipKernel B)) n) =
      diagonal μ (kernelPower μ (convolution μ A (flipKernel A)) n) := by
  let L := convolution μ A (flipKernel A)
  let M := convolution μ B (flipKernel B)
  have hc (x y) : M (x,y) = L (f x,f y) := by
    change (∫ z, B (x,z) * B (y,z) ∂μ) = ∫ z, A (f x,z) * A (f y,z) ∂μ
    have hh := integral_map (μ := μ) hg.measurable.aemeasurable
      (show Continuous (fun z => A (f x,z) * A (f y,z)) by fun_prop).aestronglyMeasurable
    rw [hg.map_eq] at hh
    simp_rw [he]
    exact hh.symm
  have hp (m : ℕ) (x y) :
      kernelPower μ M m (x,y) = kernelPower μ L m (f x,f y) := by
    induction m generalizing x y with
    | zero => exact hc x y
    | succ m ih =>
      rw [kernelPower_succ,kernelPower_succ]
      simp_rw [hc,ih]
      have hh := integral_map (μ := μ) hf.measurable.aemeasurable
        (show Continuous (fun z => L (f x,z) * kernelPower μ L m (z,f y)) by fun_prop
          ).aestronglyMeasurable
      rw [hf.map_eq] at hh
      exact hh.symm
  have hh := integral_map (μ := μ) hf.measurable.aemeasurable
    (show Continuous (fun x => kernelPower μ L n (x,x)) by fun_prop).aestronglyMeasurable
  rw [hf.map_eq] at hh
  change diagonal μ (kernelPower μ M n) = diagonal μ (kernelPower μ L n)
  unfold diagonal
  simp_rw [hp]
  exact hh.symm

theorem alternating_swap (A B : C(X × X,ℝ)) (n : ℕ) :
    diagonal μ (kernelPower μ (convolution μ A B) n) =
      diagonal μ (kernelPower μ (convolution μ B A) n) := by
  have hm (m : ℕ) :
      convolution μ B (kernelPower μ (convolution μ A B) m) =
        convolution μ (kernelPower μ (convolution μ B A) m) B := by
    induction m with
    | zero => exact (convolution_assoc μ B A B).symm
    | succ m ih =>
      simp only [kernelPower]
      rw [←convolution_assoc μ B,←convolution_assoc μ B,convolution_assoc _ _ B,
        ih,← convolution_assoc]
  cases n with
  | zero => exact diagonal_comm μ A B
  | succ n =>
    simp only [kernelPower]
    rw [convolution_assoc,hm,diagonal_comm,convolution_assoc,diagonal_comm μ _ (convolution μ B A)]


/-- The factor list need not be closed under transposition. -/
theorem cycle_bound [Fintype ι] (K : ι → C(X × X,ℝ))
    (n : ℕ) (w : List ι) (hw : w.length = 2*(n+1)) :
    ∃ i, cycleWord μ K w ≤ diagonal μ
      (kernelPower μ (convolution μ (K i) (flipKernel (K i))) n) := by
  let L (a : ι × Bool) := if a.2 then flipKernel (K a.1) else K a.1
  let s (a : ι × Bool) := (a.1,!a.2)
  have ht : Function.Involutive s := fun ⟨i,b⟩ => by simp [s]
  have hk : ∀ i, L (s i) = flipKernel (L i) := by
    rintro ⟨i,b⟩
    cases b <;> simp [L,s]
  let f (i : ι) := (i,false)
  have he (v : List ι) : wordKernel μ L (v.map f) = wordKernel μ K v := by
    induction v with
    | nil => rfl
    | cons i v ih =>
      by_cases hv : v = []
      · subst v; rfl
      rw [List.map_cons,word_cons μ L _ (by simp [hv]),word_cons μ K i hv,ih]
      rfl
  obtain ⟨⟨i,b⟩,hi⟩ := cycle_reflect μ ht hk n (w.map f) (by rwa [List.length_map])
  rw [cycleWord,he] at hi
  refine ⟨i, ?_⟩
  cases b
  · exact hi
  · exact hi.trans_eq (alternating_swap μ (flipKernel (K i)) (K i) n)

/-- An arbitrary sequence of independently reparametrized transfers
has cyclic integral bounded by the ordinary cycle of the symmetric
reference kernel on the same number of slices. -/
theorem cycle_of_changes [Fintype ι] (A : C(X × X,ℝ)) (hs : ∀ x y, A (x,y) = A (y,x))
    (K : ι → C(X × X,ℝ)) (f g : ι → X → X)
    (hf : ∀ i, MeasurePreserving (f i) μ μ) (hg : ∀ i, MeasurePreserving (g i) μ μ)
    (he : ∀ i x y, K i (x,y) = A (f i x,g i y))
    (n : ℕ) (w : List ι) (hw : w.length = 2*(n+1)) :
    cycleWord μ K w ≤ diagonal μ (kernelPower μ (convolution μ A A) n) := by
  obtain ⟨i,hi⟩ := cycle_bound μ K n w hw
  refine hi.trans_eq ((alternating_change μ (hf i) (hg i) (he i) n).trans ?_)
  rw [show flipKernel A = A by ext ⟨x,y⟩; exact hs y x]

end Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel
