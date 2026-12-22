import Mettapedia.ProbabilityTheory.TriangularTransport
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Prod

/-!
# Escape from a chart with an expanding cone

For a sequence of kernels in a product chart, suppose each transition
density on that chart is dominated by a multiple of a translated
probability density. The translations may depend on the input. If
their differences preserve a cone and expand the first coordinate in
that cone, remaining in the chart for n transitions costs a volume
factor in the expanding dimension. The initial density pays once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Metric Finset
open scoped ENNReal Classical

namespace Mettapedia.ProbabilityTheory.ConeEscape

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {n : ℕ}

abbrev Path (X : Type*) (n : ℕ) := Fin n → X

def input {X : Type*} (x : X) (y : Path X n) (i : Fin n) : X :=
  if h : i.val = 0 then x else y ⟨i.val-1,by omega⟩

def noise {X : Type*} [Sub X] (f : Fin n → X → X) (x : X) (y : Path X n) : Path X n :=
  fun i => y i - f i (input x y i)

def position {X : Type*} [Add X] (f : Fin n → X → X) (x : X) (z : Path X n) : ℕ → X
  | 0 => x
  | j+1 => if h : j < n then f ⟨j,h⟩ (position f x z j) + z ⟨j,h⟩ else x

def stay {X : Type*} [Add X] (D : Set X) (f : Fin n → X → X) (z : Path X n) : Set X :=
  {x | ∀ j ≤ n, position f x z j ∈ D}

theorem recovered {X : Type*} [AddCommGroup X] (f : Fin n → X → X) (x : X)
    (y : Path X n) {j : ℕ} (hj : j ≤ n) :
    position f x (noise f x y) j =
      if h : j = 0 then x else y ⟨j-1,by omega⟩ := by
  induction j with
  | zero => simp [position]
  | succ j ih =>
    rw [position,dite_eq_left (show j < n by omega),ih (by omega)]
    by_cases h : j = 0 <;> simp [noise,input,h]

def Cone (D : Set (E × F)) (L : ℝ) (f : Fin n → E × F → E × F) :=
  ∀ i x y, x ∈ D → y ∈ D → dist x.2 y.2 ≤ dist x.1 y.1 →
    dist (f i x).2 (f i y).2 ≤ dist (f i x).1 (f i y).1 ∧
    L * dist x.1 y.1 ≤ dist (f i x).1 (f i y).1

variable {D : Set (E × F)} {f : Fin n → E × F → E × F} {L R : ℝ}

theorem Cone.fiber (hf : Cone D L f) (hL : 0 < L)
    (hd : ∀ x ∈ D, ∀ y ∈ D, dist x.1 y.1 ≤ R)
    {z : Path (E × F) n} {u w : E} {v : F}
    (hu : (u,v) ∈ stay D f z) (hw : (w,v) ∈ stay D f z) :
    dist u w ≤ R / L^n := by
  let a := position f (u,v) z
  let b := position f (w,v) z
  have hh (j : ℕ) (hj : j ≤ n) :
      dist (a j).2 (b j).2 ≤ dist (a j).1 (b j).1 ∧
      L^j * dist u w ≤ dist (a j).1 (b j).1 := by
    induction j with
    | zero => simp [a,b,position]
    | succ j ih =>
      have h : j < n := by omega
      obtain ⟨hi,hj'⟩ := ih h.le
      obtain ⟨hc,he⟩ := hf ⟨j,h⟩ _ _ (hu j h.le) (hw j h.le) hi
      have ha : a (j+1) = f ⟨j,h⟩ (a j) + z ⟨j,h⟩ := dite_eq_left h
      have hb : b (j+1) = f ⟨j,h⟩ (b j) + z ⟨j,h⟩ := dite_eq_left h
      rw [ha,hb,pow_succ',mul_assoc]
      simp only [Prod.fst_add,Prod.snd_add,dist_add_right]
      exact ⟨hc,(mul_le_mul_of_nonneg_left hj' hL.le).trans he⟩
  rw [le_div_iff₀' (by positivity)]
  exact (hh n le_rfl).2.trans (hd _ (hu _ le_rfl) _ (hw _ le_rfl))

section Measurability

variable {X : Type*} [MeasurableSpace X] [AddCommGroup X] [MeasurableAdd₂ X]
  {g : Fin n → X → X}

theorem position_measurable (hg : ∀ i, Measurable (g i)) (j : ℕ) :
    Measurable fun p : X × Path X n => position g p.1 p.2 j := by
  induction j with
  | zero => exact measurable_fst
  | succ j ih =>
    by_cases h : j < n
    · simp only [position,dite_eq_left h]
      exact ((hg ⟨j,h⟩).comp ih).add ((measurable_pi_apply _).comp measurable_snd)
    · simp only [position,dite_eq_right h]
      exact measurable_fst

theorem stay_measurable (hg : ∀ i, Measurable (g i)) {S : Set X} (hs : MeasurableSet S) :
    MeasurableSet {p : X × Path X n | p.1 ∈ stay S g p.2} := by
  change MeasurableSet {p : X × Path X n | ∀ j ≤ n, position g p.1 p.2 j ∈ S}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j : ℕ => MeasurableSet.iInter fun _ : j ≤ n =>
    (position_measurable hg j) hs

theorem preserve [MeasurableNeg X] (μ : Measure X) [SigmaFinite μ] [μ.IsAddRightInvariant]
    (hg : ∀ i, Measurable (g i)) (x : X) :
    MeasurePreserving (noise g x) (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ => μ) := by
  refine measurePreserving_triangular (fun _ => μ) Fin.val
    (fun i y a => a - g i (input x y i)) (fun i => ?_) (fun i y y' h => ?_)
    (fun i y => measurePreserving_sub_right μ _)
  · apply Measurable.sub measurable_snd
    apply (hg i).comp
    by_cases h : i.val = 0
    · simp only [input,dite_eq_left h]
      exact measurable_const
    · simp only [input,dite_eq_right h]
      exact (measurable_pi_apply _).comp measurable_fst
  · have hi : input x y i = input x y' i := by
      unfold input
      split
      · rfl
      · exact h _ (by simp; omega)
    rw [hi]

end Measurability

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]

def cost (R L : ℝ) (n : ℕ) :=
  ENNReal.ofReal ((R / L^n) ^ Module.finrank ℝ E) * μ (ball 0 1) * ν (closedBall 0 R)

theorem Cone.volume (hf : Cone D L f) (hL : 0 < L) (hR : 0 ≤ R)
    (hd : ∀ x ∈ D, ∀ y ∈ D, dist x.1 y.1 ≤ R) (hv : ∀ x ∈ D, ‖x.2‖ ≤ R)
    (hm : ∀ i, Measurable (f i)) (hD : MeasurableSet D) (z : Path (E × F) n) :
    (μ.prod ν) (stay D f z) ≤ cost μ ν R L n := by
  have hs : MeasurableSet (stay D f z) :=
    (measurable_id.prodMk (measurable_const (a := z))) (stay_measurable hm hD)
  let c := ENNReal.ofReal ((R / L^n)^Module.finrank ℝ E) * μ (ball 0 1)
  rw [Measure.prod_apply_symm hs]
  change _ ≤ c * ν (closedBall 0 R)
  rw [← lintegral_indicator_const measurableSet_closedBall]
  apply lintegral_mono
  intro v
  let S := (fun u : E => (u,v)) ⁻¹' stay D f z
  change μ S ≤ _
  rcases S.eq_empty_or_nonempty with h|⟨w,hw⟩
  · rw [h,measure_empty]
    exact zero_le
  have hx : (w,v) ∈ stay D f z := hw
  have hy : v ∈ closedBall (0:F) R := by
    rw [mem_closedBall,dist_zero_right]
    exact hv _ (hx 0 (Nat.zero_le _))
  rw [Set.indicator_of_mem hy]
  have hi : S ⊆ closedBall w (R/L^n) := fun _ h => hf.fiber hL hd h hx
  exact (measure_mono hi).trans_eq (μ.addHaar_closedBall w (by positivity))

/-- A common probability density in the noise variables suffices.
It may couple distinct times. Only the pointwise upper bound along
paths staying in the chart is required. -/
theorem Cone.escape (hf : Cone D L f) (hL : 0 < L) (hR : 0 ≤ R)
    (hd : ∀ x ∈ D, ∀ y ∈ D, dist x.1 y.1 ≤ R) (hv : ∀ x ∈ D, ‖x.2‖ ≤ R)
    (hm : ∀ i, Measurable (f i)) (hD : MeasurableSet D)
    {G : Path (E × F) n → ℝ≥0∞} (hg : Measurable G)
    (hn : (∫⁻ z, G z ∂Measure.pi (fun _ => μ.prod ν)) = 1)
    (P : E × F → Path (E × F) n → ℝ≥0∞) {C : ℝ≥0∞}
    (hp : ∀ x ∈ D, ∀ y, (∀ i, y i ∈ D) → P x y ≤ C * G (noise f x y)) :
    (∫⁻ x, ∫⁻ y, {y : Path (E × F) n | x ∈ D ∧ ∀ i, y i ∈ D}.indicator (P x) y
      ∂Measure.pi (fun _ => μ.prod ν) ∂μ.prod ν) ≤ C * cost μ ν R L n := by
  let X := E × F
  let Y := Path (E × F) n
  let M := (μ.prod ν)
  let N := Measure.pi (fun _ : Fin n => M)
  let H (x : E × F) (z : Path (E × F) n) :=
    (stay D f z).indicator (fun _ => C * G z) x
  have hh : Measurable (Function.uncurry H) := by
    have he : Function.uncurry H = {p : X × Y | p.1 ∈ stay D f p.2}.indicator
        (fun p => C * G p.2) := by
      ext1 p
      simp only [Function.uncurry,H,Set.indicator]
      rfl
    rw [he]
    exact (measurable_const.mul (hg.comp measurable_snd)).indicator (stay_measurable hm hD)
  apply le_trans (b := ∫⁻ x, ∫⁻ z, H x z ∂N ∂M)
  · apply lintegral_mono
    intro x
    have hxm : Measurable (H x) := hh.comp (measurable_const.prodMk measurable_id)
    refine le_trans ?_ ((preserve M hm x).lintegral_comp hxm).le
    apply lintegral_mono
    intro y
    by_cases h : x ∈ D ∧ ∀ i, y i ∈ D
    · have he : x ∈ stay D f (noise f x y) := by
        intro j hj
        rw [recovered f x y hj]
        split
        · exact h.1
        · exact h.2 _
      apply (Set.indicator_of_mem (s := {y : Path (E × F) n | x ∈ D ∧ ∀ i, y i ∈ D})
        (show y ∈ _ from h) (P x)).le.trans
      exact (hp x h.1 y h.2).trans_eq (Set.indicator_of_mem he (fun _ => C * G (noise f x y))).symm
    · exact (Set.indicator_of_notMem (s := {y : Path (E × F) n | x ∈ D ∧ ∀ i, y i ∈ D})
        (show y ∉ _ from h) (P x)).le.trans zero_le
  · rw [lintegral_lintegral_swap hh.aemeasurable]
    apply le_trans (b := ∫⁻ z, C * G z * cost μ ν R L n ∂N)
    · apply lintegral_mono
      intro z
      have hs : MeasurableSet (stay D f z) :=
        (measurable_id.prodMk (measurable_const (a := z))) (stay_measurable hm hD)
      simp only [H,lintegral_indicator_const hs]
      exact mul_le_mul_right (hf.volume μ ν hL hR hd hv hm hD z) _
    · rw [lintegral_mul_const (f := fun z => C * G z) _ (measurable_const.mul hg),lintegral_const_mul _ hg]
      change C * (∫⁻ z, G z ∂Measure.pi (fun _ => μ.prod ν)) * _ ≤ _
      rw [hn,mul_one]

/-- Application to a product of transition densities, dominated on
one chart by the same translates as in the cone hypothesis. -/
theorem Cone.killed (hf : Cone D L f) (hL : 0 < L) (hR : 0 ≤ R)
    (hd : ∀ x ∈ D, ∀ y ∈ D, dist x.1 y.1 ≤ R) (hv : ∀ x ∈ D, ‖x.2‖ ≤ R)
    (hm : ∀ i, Measurable (f i)) (hD : MeasurableSet D)
    (g : Fin n → E × F → ℝ) (hg : ∀ i, Measurable (g i))
    (hg₀ : ∀ i z, 0 ≤ g i z) (hg₁ : ∀ i, (∫ z, g i z ∂μ.prod ν) = 1)
    (p : Fin n → E × F → E × F → ℝ≥0∞) {C K : ℝ≥0∞}
    (hp : ∀ i x y, x ∈ D → y ∈ D → p i x y ≤ C * ENNReal.ofReal (g i (y - f i x)))
    (w : E × F → ℝ≥0∞) (hw : ∀ x ∈ D, w x ≤ K) :
    (∫⁻ x, ∫⁻ y, {y : Path (E × F) n | x ∈ D ∧ ∀ i, y i ∈ D}.indicator
      (fun y => w x * ∏ i, p i (input x y i) (y i)) y
        ∂Measure.pi (fun _ => μ.prod ν) ∂μ.prod ν) ≤ K * C^n * cost μ ν R L n := by
  let G (z : Path (E × F) n) := ENNReal.ofReal (∏ i, g i (z i))
  have hG : Measurable G :=
    (Finset.measurable_fun_prod _ fun i _ => (hg i).comp (measurable_pi_apply i)).ennreal_ofReal
  have hn : (∫⁻ z, G z ∂Measure.pi (fun _ => μ.prod ν)) = 1 :=
    triangular_density (fun _ => μ.prod ν) Fin.val (fun _ _ => id)
      (fun _ => measurable_snd) (fun _ _ _ _ => rfl) (fun _ _ => MeasurePreserving.id _)
      g hg hg₀ hg₁
  refine hf.escape μ ν hL hR hd hv hm hD hG hn _ ?_
  intro x hx y hy
  have hi (i) : input x y i ∈ D := by unfold input; split; exact hx; exact hy _
  rw [mul_assoc K]
  refine mul_le_mul' (hw x hx) ?_
  have h := Finset.prod_le_prod' (s := univ) (fun i _ => hp i _ _ (hi i) (hy i))
  rw [Finset.prod_mul_distrib,Finset.prod_const,card_univ,Fintype.card_fin] at h
  unfold G noise
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hg₀ i _)]
  exact h

end Mettapedia.ProbabilityTheory.ConeEscape
