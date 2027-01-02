import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGauge
import Mettapedia.QuantumTheory.YangMills.CenteredWilsonMoments

/-!
# An exact reflection of the ordered sixteen-path block

Reflect about the middle of the first edge of every cell, reversing
that edge. The first step in the connector always uses this axis when
its bit is set. Changing its base point therefore introduces just one
common gauge frame at each coarse site. This frame depends on the
input field. Averaging over the output gauges before changing variables
removes it without any pointwise symmetry assumption on the kernel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedReflection
open StrongCouplingCrossing WilsonDyadicGeometry MaxwellAveragedBlock
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedPaths
open SU2WilsonAveragedBlock SU2WilsonAveragedKernel SU2WilsonAveragedGauge

variable {n : ℕ} {E : Type*} [Group E]

def mirror : V14HypercubicFDCensus.Hypercubic4 :=
  ⟨Equiv.refl _,fun i => decide (i = 0)⟩

def sites (a : ZMod (n+3)) : Site 4 n ≃ Site 4 n :=
  let f : Site 4 n → Site 4 n := fun x i => if i = 0 then a - x i else x i
  have hf : Function.Involutive f := by
    intro x
    funext i
    by_cases h : i = 0 <;> simp [f,h]
  hf.toPerm

lemma sites_apply (a : ZMod (n+3)) (x : Site 4 n) (i : Fin 4) :
    sites a x i = if i = 0 then a - x i else x i := rfl

lemma sites_step (a : ZMod (n+3)) (x : Site 4 n) (i : Fin 4) :
    sites a (x + step i) =
      if i = 0 then sites a x - step i else sites a x + step i := by
  funext j
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0 <;> simp [sites_apply,step,hj]
    abel
  · by_cases hj : j = 0 <;> simp [sites_apply,step,hi,hj,Ne.symm hi]

lemma respects (a : ZMod (n+3)) :
    CenteredWords.Respects mirror step step (sites a) := by
  rintro x ⟨i,_|_⟩
  · by_cases hi : i = 0 <;>
      simp [CenteredWords.delta,CenteredWords.letter,mirror,sites_step,hi,sub_eq_add_neg]
  · have hh := sites_step a (x - step i) i
    rw [sub_add_cancel] at hh
    by_cases hi : i = 0
    · simp only [hi,↓reduceIte] at hh
      simpa [CenteredWords.delta,CenteredWords.letter,mirror,hi,← sub_eq_add_neg] using
        (eq_sub_iff_add_eq.mp hh).symm
    · simp only [hi,↓reduceIte] at hh
      simpa [CenteredWords.delta,CenteredWords.letter,mirror,hi,← sub_eq_add_neg] using
        (sub_eq_of_eq_add hh).symm

def reflect (a : ZMod (n+3)) (U : Link 4 n → E) : Link 4 n → E :=
  CenteredWords.pull mirror step (sites a) U

lemma read (a : ZMod (n+3)) (U : Link 4 n → E) (x : Site 4 n) (i : Fin 4) :
    reflect a U (x,i) =
      if i = 0 then (U (sites a x - step i,i))⁻¹ else U (sites a x,i) := by
  simp [reflect,CenteredWords.pull,CenteredWords.read,CenteredWords.letter,mirror]

def upper (a : ZMod (n+3)) := doubleCoordinate n a + 1

def flipBit (ε : Cell 4) : Cell 4 := fun i => if i = 0 then 1 - ε i else ε i

lemma flipBit_inv : Function.Involutive flipBit := by
  intro ε
  funext i
  by_cases hi : i = 0 <;> simp [flipBit,hi]

lemma sites_anchor (a : ZMod (n+3)) (x : Site 4 n) :
    sites (upper a) (doubleSite x) = doubleSite (sites a x) + step 0 := by
  funext i
  by_cases h : i = 0 <;> simp [sites_apply,upper,doubleSite,h,step]
  abel

lemma sites_point (a : ZMod (n+3)) (x : Site 4 n) (ε : Cell 4) :
    sites (upper a) (cellPoint x ε) = cellPoint (sites a x) (flipBit ε) := by
  funext i
  by_cases h : i = 0
  · subst i
    simp [sites_apply,cellPoint,upper,cellOffset,doubleSite,flipBit]
    generalize ε 0 = c
    fin_cases c <;> norm_num
    abel
  · simp [cellPoint,sites_apply,cellOffset,doubleSite,flipBit,h]


def across (a : ZMod (n+3)) (U : Link 4 (doubleIndex n) → E) (x : Site 4 n) : E :=
  (U (doubleSite (sites a x),0))⁻¹

private def rest (ε : Cell 4) :=
  (if ε 1 = 1 then [(1 : Fin 4)] else []) ++
  (if ε 2 = 1 then [2] else []) ++ (if ε 3 = 1 then [3] else [])

private lemma directions_first (ε : Cell 4) :
    directions ε = if ε 0 = 1 then 0 :: rest ε else rest ε := by
  by_cases h : ε 0 = 1 <;> simp [directions,rest,h]

private lemma tail_walk (a : ZMod (n+3)) (U : Link 4 n → E)
    (x : Site 4 n) (ds : List (Fin 4)) (hd : 0 ∉ ds) :
    walk (reflect a U) x ds = walk U (sites a x) ds := by
  induction ds generalizing x with
  | nil => rfl
  | cons i ds ih =>
    have hi : i ≠ 0 := by intro h; exact hd (by simp [h])
    simp only [walk,read,hi,↓reduceIte,ih _ (by aesop),sites_step]

/-- Reflection through the edge only changes the common initial frame. -/
theorem connector_reflect (a : ZMod (n+3)) (U : Link 4 (doubleIndex n) → E)
    (x : Site 4 n) (ε : Cell 4) :
    connector (reflect (upper a) U) x ε =
      across a U x * connector U (sites a x) (flipBit ε) := by
  have ht : 0 ∉ rest ε := by
    simp [rest]
  have hf : rest (flipBit ε) = rest ε := by simp [rest,flipBit]
  rw [connector,connector,directions_first,directions_first,hf]
  have hv : flipBit ε 0 = 1 - ε 0 := rfl
  rw [hv]
  generalize ε 0 = b
  fin_cases b <;> norm_num [walk,tail_walk _ _ _ _ ht,sites_step,sites_anchor,read,across]

private lemma points_step (x : Site 4 n) (ε : Cell 4) (i : Fin 4) :
    cellPoint (x + step i) ε = cellPoint x ε + step i + step i := by
  simp only [cellPoint,doubleSite_add,doubleSite_step]
  abel

/-- All sixteen ordered paths transform, including the reversed product
on the reflected axis. -/
theorem path_reflect (a : ZMod (n+3)) (U : Link 4 (doubleIndex n) → E)
    (x : Site 4 n) (i : Fin 4) (ε : Cell 4) :
    path (reflect (upper a) U) (x,i) ε =
      across a U x *
      (if i = 0 then (path U (sites a x - step i,i) (flipBit ε))⁻¹
        else path U (sites a x,i) (flipBit ε)) *
      (across a U (x + step i))⁻¹ := by
  by_cases hi : i = 0
  · subst i
    have hh := points_step (sites a x - step 0) (flipBit ε) 0
    rw [sub_add_cancel] at hh
    simp only [path,connector_reflect,read,sites_step,sites_point,↓reduceIte,
      sub_add_cancel,hh,add_sub_cancel_right]
    group
  · simp only [path,connector_reflect,read,sites_step,sites_point,hi,↓reduceIte]
    group

theorem mean_reflect (a : ZMod (n+3)) (U : Field (doubleIndex n))
    (x : Site 4 n) (i : Fin 4) :
    mean (reflect (upper a) U) (x,i) =
      quaternion (across a U x) *
      (if i = 0 then star (mean U (sites a x - step i,i)) else mean U (sites a x,i)) *
      quaternion (across a U (x + step i))⁻¹ := by
  have he (f : Cell 4 → ℍ) : ∑ ε, f (flipBit ε) = ∑ ε, f ε :=
    Equiv.sum_comp flipBit_inv.toPerm f
  by_cases hi : i = 0
  · simp only [hi,↓reduceIte,mean,path_reflect,quaternion_mul,
      SU2WilsonAveragedLinearization.quaternion_inv_star,star_sum,Quaternion.star_smul,
      mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul]
    rw [← he (fun ε => quaternion (across a U x) *
      star (quaternion (path U (sites a x - step 0,0) ε)) *
      star (quaternion (across a U (x + step 0))))]
  · simp only [hi,↓reduceIte,mean,path_reflect,quaternion_mul,quaternion_inv,
      mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul]
    rw [← he (fun ε => quaternion (across a U x) * quaternion (path U (sites a x,i) ε) *
      (quaternion (across a U (x + step i)))⁻¹)]

/-- The compensating gauge is determined by the fine field and is
shared by every direction at the reflected site. -/
theorem density_reflect (a : ZMod (n+3)) (s : ℝ) (U : Field (doubleIndex n)) (V : Field n) :
    density n s (WilsonDyadicGeometry.gaugeAct (across a U) (reflect a V),
      reflect (upper a) U) = density n s (V,U) := by
  refine prod_equiv (SU2CenteredBlock.Block.links mirror step (sites a)) (fun _ => by simp) ?_
  rintro ⟨x,i⟩ _
  change rho s (mean (reflect (upper a) U) (x,i))
    (across a U x * reflect a V (x,i) * (across a U (x + step i))⁻¹) = _
  rw [mean_reflect, ← frame_apply, rho_frame, read]
  by_cases hi : i = 0
  · simp [hi,SU2CenteredBlock.Block.links,mirror,SU2CenteredBlock.rho_star]
  · simp [hi,SU2CenteredBlock.Block.links,mirror]

lemma preserving (a : ZMod (n+3)) :
    MeasurePreserving (reflect a) (volume : Measure (Field n)) volume :=
  SU2CenteredBlock.preserving_pull mirror step (sites a)

lemma involutive (a : ZMod (n+3)) :
    Function.Involutive (reflect a (E := E)) := by
  intro U
  funext l
  rcases l with ⟨x,i⟩
  have hh (y : Site 4 n) : sites a (sites a y) = y := by
    funext j
    by_cases hj : j = 0 <;> simp [sites_apply,hj]
  by_cases hi : i = 0
  · subst i
    have hu := sites_step a (sites a x - step 0) 0
    simp only [sub_add_cancel,hh,↓reduceIte] at hu
    simp [read,← hu]
  · simp [read,hi,hh]

def rotate (a : ZMod (n+3)) (g : Site 4 n → E) := fun x => g (sites a x)

lemma reflect_gauge (a : ZMod (n+3)) (g : Site 4 n → E) (V : Link 4 n → E) :
    reflect a (WilsonDyadicGeometry.gaugeAct g V) =
      WilsonDyadicGeometry.gaugeAct (rotate a g) (reflect a V) := by
  funext l
  rcases l with ⟨x,i⟩
  by_cases hi : i = 0 <;>
    simp [read,WilsonDyadicGeometry.gaugeAct,rotate,sites_step,hi,mul_assoc]


private lemma gauge_mul (g h : Site 4 n → E) (V : Link 4 n → E) :
    WilsonDyadicGeometry.gaugeAct (g*h) V =
      WilsonDyadicGeometry.gaugeAct g (WilsonDyadicGeometry.gaugeAct h V) := by
  funext l
  simp [WilsonDyadicGeometry.gaugeAct,mul_assoc]

private lemma gauge_cont [TopologicalSpace E] [IsTopologicalGroup E] (V : Link 4 n → E) :
    Continuous (fun g : Site 4 n → E => WilsonDyadicGeometry.gaugeAct g V) := by
  apply continuous_pi
  intro l
  exact ((continuous_apply _).mul continuous_const).mul (continuous_apply _).inv

def averaged (s : ℝ) (V : Field n) (U : Field (doubleIndex n)) :=
  ∫ g : Site 4 n → SU2, density n s (WilsonDyadicGeometry.gaugeAct g V,U)

/-- Integration over the independent output gauges absorbs the fine
edge chosen by the change of anchor. -/
theorem averaged_reflect (a : ZMod (n+3)) (s : ℝ) (U : Field (doubleIndex n)) (V : Field n) :
    averaged s (reflect a V) (reflect (upper a) U) = averaged s V U := by
  let G := fun g : Site 4 n → SU2 =>
    density n s (WilsonDyadicGeometry.gaugeAct g (reflect a V),reflect (upper a) U)
  have hc : Continuous G :=
    (density n s).continuous.comp ((gauge_cont _).prodMk continuous_const)
  have hr : MeasurePreserving (rotate a) (volume : Measure (Site 4 n → SU2)) volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Site 4 n => SU2) (sites a)).symm
  have hm := (measurePreserving_mul_left volume (across a U)).comp hr
  have hi := integral_map_of_stronglyMeasurable (μ := volume) hm.measurable hc.stronglyMeasurable
  rw [hm.map_eq] at hi
  change (∫ g, G g) = _
  rw [hi]
  apply integral_congr_ae
  filter_upwards [] with g
  change density n s (WilsonDyadicGeometry.gaugeAct (across a U * rotate a g) (reflect a V),
    reflect (upper a) U) = density n s (WilsonDyadicGeometry.gaugeAct g V, U)
  rw [gauge_mul,← reflect_gauge,density_reflect]

theorem averaged_integral (s : ℝ) (W : C(Field (doubleIndex n),ℝ))
    (hW : ∀ (g : Site 4 (doubleIndex n) → SU2) U, W (WilsonDyadicGeometry.gaugeAct g U)=W U)
    (V : Field n) :
    (∫ U, W U * averaged s V U) = coarseDensity n s W V := by
  let G := fun U : Field (doubleIndex n) => fun g : Site 4 n → SU2 =>
    W U * density n s (WilsonDyadicGeometry.gaugeAct g V,U)
  have hc : Continuous (Function.uncurry G) :=
    (W.continuous.comp continuous_fst).mul
      ((density n s).continuous.comp (((gauge_cont V).comp continuous_snd).prodMk continuous_fst))
  have hi := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := volume.prod volume)
  unfold averaged
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  change (∫ g : Site 4 n → SU2, coarseDensity n s W (WilsonDyadicGeometry.gaugeAct g V)) = _
  simp_rw [coarseDensity_gauge n s W hW]
  simp

/-- An incoming reflection about the middle of the dyadic cells gives
an outgoing reflection at the requested plane. The incoming density may
already contain interactions from previous integrations. -/
theorem coarse_reflect (a : ZMod (n+3)) (s : ℝ) (W : C(Field (doubleIndex n),ℝ))
    (hW : ∀ (g : Site 4 (doubleIndex n) → SU2) U, W (WilsonDyadicGeometry.gaugeAct g U)=W U)
    (hr : ∀ U, W (reflect (upper a) U) = W U) (V : Field n) :
    coarseDensity n s W (reflect a V) = coarseDensity n s W V := by
  have hc : Continuous (averaged s (reflect a V)) := by
    let H := fun U : Field (doubleIndex n) => fun g : Site 4 n → SU2 =>
      density n s (WilsonDyadicGeometry.gaugeAct g (reflect a V),U)
    have hh : Continuous (Function.uncurry H) :=
      (density n s).continuous.comp
        (((gauge_cont _).comp continuous_snd).prodMk continuous_fst)
    have ht := continuous_parametric_integral_of_continuous (μ := volume) hh isCompact_univ
    rw [Measure.restrict_univ] at ht
    exact ht
  have hm := preserving (upper a)
  have hi := integral_map_of_stronglyMeasurable (μ := volume) hm.measurable
    (W.continuous.mul hc).stronglyMeasurable
  rw [hm.map_eq] at hi
  rw [← averaged_integral s W hW,← averaged_integral s W hW]
  change (∫ U, W U * averaged s (reflect a V) U) = _
  refine hi.trans ?_
  apply integral_congr_ae
  filter_upwards [] with U
  change W (reflect (upper a) U) * averaged s (reflect a V) (reflect (upper a) U) =
    W U * averaged s V U
  rw [hr,averaged_reflect]


/-- Any number of integrations, with an arbitrary gauge-invariant
initial interaction invariant under every parallel reflection. -/
theorem chain_reflect (n : ℕ) (s : ℝ) : ∀ j (W : C(Field (scaleIndex n j), ℝ)),
    (∀ (g : Site 4 (scaleIndex n j) → SU2) U, W (WilsonDyadicGeometry.gaugeAct g U)=W U) →
    (∀ a U, W (reflect a U) = W U) →
    ∀ a V, SU2WilsonAveragedChain.density n s j W (reflect a V) =
      SU2WilsonAveragedChain.density n s j W V := by
  intro j
  induction j with
  | zero => intro W _ hr; exact hr
  | succ j ih =>
    intro W hW hr
    exact ih (coarseDensity (scaleIndex n j) s W) (coarseDensity_gauge _ _ W hW)
      (fun a => coarse_reflect a s W hW (hr (upper a)))

/-- The actual ordered Wilson chain. No repair, parity averaging,
large-coupling bound or truncation is needed for this identity. -/
theorem wilson_reflect (n j : ℕ) (β s : ℝ) (a : ZMod (n+3)) (V : Field n) :
    let W := SU2CenteredBlock.wilson (step (d := 4) (n := scaleIndex n j)) β
    SU2WilsonAveragedChain.density n s j W (reflect a V) =
      SU2WilsonAveragedChain.density n s j W V := by
  apply chain_reflect
  · intro g U
    exact congrArg (fun x => Real.exp (-β * x)) (SU2CenteredBlock.action_gauge step U g)
  · intro b U
    exact congrArg (fun x => Real.exp (-β * x)) (SU2CenteredBlock.action_pull (respects b) U)

theorem generated_reflect (n j : ℕ) (β s : ℝ) (a : ZMod (n+3)) (V : Field n) :
    let W := SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n j) β
    SU2WilsonAveragedChain.density n s (j+1) W (reflect a V) =
      SU2WilsonAveragedChain.density n s (j+1) W V := by
  have hw : SU2CenteredBlock.wilson (step (d := 4) (n := scaleIndex n (j+1))) β =
      SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n j) β :=
    CenteredTileBound.Exchange.cube_wilson β (scaleIndex n j)
  dsimp only
  rw [← hw]
  exact wilson_reflect n (j+1) β s a V

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedReflection
