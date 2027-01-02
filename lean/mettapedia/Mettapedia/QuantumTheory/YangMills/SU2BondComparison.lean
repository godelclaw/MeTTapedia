import Mettapedia.QuantumTheory.YangMills.TransferBondReflection
import Mettapedia.QuantumTheory.YangMills.SU2TemporalMoment

/-!
# Comparing independently weakened Wilson couplings by bond reflection

Normalize each SU(2) plaquette separately by its one-matrix integral.
On a rectangular torus a pair of opposite bond reflections can restore
the couplings in every plane containing a given even axis. The other
planes can be copied from any of the original slices. In particular,
a plane that has already been fully restored stays restored.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset Mettapedia.Analysis
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace.BondComparison

open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential)
open SU2WilsonAveragedClassical (kernelCorrection)
open SU2CenteredBlock CenteredConnectors CenteredWords
open CompactTransferGap
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open StrongCouplingCrossing (Plane)
open StrongCouplingTransferGap.WilsonFinite (planeEquiv)
open V14HypercubicFDCensus (Hypercubic4)

abbrev Strength (X : Type) := X → Axis → Axis → ℝ
abbrev Target := Axis → Axis → ℝ

variable {X Y : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]

def logFactor (s : ℝ) (u : SU2) := kernelCorrection s - s * potential u

def exponent (e : Axis → X) (s : Strength X) (U : Field X SU2) :=
  ∑ p : Plane 4, ∑ x, logFactor (s x p.1.1 p.1.2)
    (face e U x (p.1.1,false) (p.1.2,false))

def mass (e : Axis → X) (s : Strength X) := ∫ U, Real.exp (exponent e s U)

theorem twice (e : Axis → X) {s : Strength X} (hs : ∀ x i j, s x j i = s x i j)
    (U : Field X SU2) :
    2 * exponent e s U = ∑ i, ∑ j, if i = j then 0 else
      ∑ x, logFactor (s x i j) (face e U x (i,false) (j,false)) := by
  let f (i j : Axis) := if i = j then 0 else
    ∑ x, logFactor (s x i j) (face e U x (i,false) (j,false))
  have hs' (i j) : f j i = f i j := by
    by_cases h : i = j
    · subst j; rfl
    simp only [f,h,Ne.symm h,↓reduceIte]
    refine sum_congr rfl fun x _ => ?_
    rw [hs x i j,face_swap e U x (i,false) (j,false),logFactor,logFactor,
      WilsonBianchi.potential_inverse]
  rw [←ordered_planes f hs' (by simp [f])]
  refine congrArg (fun z : ℝ => 2 * z) ?_
  unfold exponent
  refine sum_congr rfl fun p _ => ?_
  simp [f,show p.1.1 ≠ p.1.2 from ne_of_lt p.2]

theorem change_frame {e : Axis → X} {f : Axis → Y} {p : Equiv.Perm Axis} {q : X ≃ Y}
    (ht : Respects ⟨p,fun _ => false⟩ e f q) {s : Strength Y}
    (hs : ∀ y i j, s y j i = s y i j) :
    mass f s = mass e (fun x i j => s (q x) (p i) (p j)) := by
  let h : Hypercubic4 := ⟨p,fun _ => false⟩
  let a (x i j) := s (q x) (p i) (p j)
  have he (V : Field Y SU2) : exponent e a (pull h f q V) = exponent f s V := by
    apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
    rw [twice e (s := a) (fun _ _ _ => hs _ _ _),twice f hs]
    refine Fintype.sum_equiv p _ _ fun i => Fintype.sum_equiv p _ _ fun j => ?_
    simp only [p.apply_eq_iff_eq]
    split
    · rfl
    refine Fintype.sum_equiv q _ _ fun x => ?_
    have hf : face e (pull h f q V) x (i,false) (j,false) =
        face f V (q x) (p i,false) (p j,false) := by
      unfold h
      simp only [face,ht.read_map,ht _ _]
      rfl
    rw [hf]
  let F (U) := Real.exp (exponent e a U)
  have hc : Continuous F := by
    unfold F exponent logFactor
    simp only [face,CenteredWords.read,Bool.false_eq_true,ite_false]
    fun_prop
  have hm := preserving_pull h f q
  have hi := integral_map (μ := (volume : Measure (Field Y SU2)))
    hm.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq] at hi
  refine Eq.trans ?_ hi.symm
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  dsimp only [F]
  rw [he]

variable (e : Fin 3 → X) {T : ℕ} [NeZero T]

def spatial (s : Strength (ZMod T × X)) (t : ZMod T) : C(Row X, ℝ) :=
  ⟨fun U => Real.exp (∑ p : Plane 3, ∑ x, logFactor (s (t,x) p.1.1.succ p.1.2.succ)
    (U (x,p.1.1) * U (x+e p.1.1,p.1.2) * (U (x+e p.1.2,p.1.1))⁻¹ * (U (x,p.1.2))⁻¹)),
    by unfold logFactor; fun_prop⟩

def electricStrength (s : Strength (ZMod T × X)) (t : ZMod T) (l : X × Fin 3) : ℝ :=
  s (t,l.1) 0 l.2.succ

theorem decompose (s : Strength (ZMod T × X)) (U : ZMod T → Row X) (g : ZMod T → Times X) :
    Real.exp (exponent (frame e T) s (assemble U g)) =
      (∏ t, spatial e s t (U t)) *
        ∏ t, temporalFactor e 0 (electricStrength s t) (U t) (U (t+1)) (g t) := by
  unfold exponent
  rw [← Equiv.sum_comp (planeEquiv 3), Fintype.sum_sum_type]
  have ht (i : Fin 3) : planeEquiv 3 (.inl i) = ⟨(0,i.succ), by simp⟩ := rfl
  have hs (p : Plane 3) : planeEquiv 3 (.inr p) =
      ⟨(p.1.1.succ,p.1.2.succ), by simpa using p.2⟩ := rfl
  simp only [temporalFactor,half,neg_zero,zero_mul,Real.exp_zero,one_mul,coupling_exp,spatial,
    ContinuousMap.coe_mk,← Real.exp_sum,← Real.exp_add,Real.exp_eq_exp,
    Fintype.sum_prod_type,ht,hs,face,CenteredWords.read,delta, Bool.false_eq_true, ite_false,
    frame,Fin.cases_zero, Fin.cases_succ,assemble,Prod.fst_add,Prod.snd_add,add_zero,
    electricStrength,logFactor,electric]
  rw [add_comm]
  congr 1
  · exact sum_comm
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm

theorem mass_split (s : Strength (ZMod T × X)) :
    mass (frame e T) s = ∫ U : ZMod T → Row X, (∏ t, spatial e s t (U t)) *
      ∏ t, temporalKernel e 0 (electricStrength s t) (U t,U (t+1)) := by
  unfold mass
  rw [← split_preserving.integral_comp']
  simp_rw [split_apply,decompose]
  have hc : Continuous (fun p : (ZMod T → Row X) × (ZMod T → Times X) =>
      (∏ t, spatial e s t (p.1 t)) *
      ∏ t, temporalFactor e 0 (electricStrength s t) (p.1 t) (p.1 (t+1)) (p.2 t)) := by
    unfold temporalFactor half surface coupling SU2WilsonAveragedKernel.linkKernel turn
    simp only [SU2WilsonAveragedKernel.rho, SU2WilsonAveragedKernel.weight,
      ContinuousMap.coe_mk,SU2WilsonAveragedKernel.pairing]
    fun_prop
  rw [integral_prod _ (integrable_continuous_fun _ hc)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [integral_const_mul]
  exact congrArg (fun z => (∏ t, spatial e s t (U t)) * z)
    (integral_fintype_prod_eq_prod
      (fun t => temporalFactor e 0 (electricStrength s t) (U t) (U (t+1))))

def restored (B : Target) (s : Strength (ZMod T × X)) (a : ZMod T → ZMod T) :
    Strength (ZMod T × X) :=
  fun x i j => if i = 0 ∨ j = 0 then B i j else s (a x.1,x.2) i j

omit [NeZero T] in
theorem spatial_restored (B : Target) (s : Strength (ZMod T × X)) (a : ZMod T → ZMod T)
    (t : ZMod T) : spatial e (restored B s a) t = spatial e s (a t) := by
  have hr (x : X) (p : Plane 3) :
      restored B s a (t,x) p.1.1.succ p.1.2.succ = s (a t,x) p.1.1.succ p.1.2.succ := by
    simp [restored]
  ext U
  have h := sum_congr (rfl : (univ : Finset (Plane 3)) = univ) fun p _ =>
    sum_congr (rfl : (univ : Finset X) = univ) fun x _ =>
      congrArg (fun z : ℝ => logFactor z (U (x,p.1.1) * U (x+e p.1.1,p.1.2) *
        (U (x+e p.1.2,p.1.1))⁻¹ * (U (x,p.1.2))⁻¹)) (hr x p)
  exact congrArg Real.exp h

omit [AddCommGroup X] [Fintype X] [NeZero T] in
theorem electric_restored (B : Target) (s : Strength (ZMod T × X)) (a : ZMod T → ZMod T)
    (t : ZMod T) :
    electricStrength (restored B s a) t = fun l => B 0 l.2.succ := by
  ext
  simp [electricStrength,restored]

theorem restore_time (hT : Even T) {B : Target} {s : Strength (ZMod T × X)}
    (hb : ∀ i j, 0 ≤ B i j) (hs : ∀ x i j, 0 ≤ s x i j)
    (hu : ∀ x i j, s x i j ≤ B i j) :
    ∃ a : ZMod T → ZMod T, mass (frame e T) s ≤ mass (frame e T) (restored B s a) := by
  let r : Option (ZMod T) → X × Fin 3 → ℝ
    | none => fun l => B 0 l.2.succ
    | some t => electricStrength s t
  have hr (j : Option (ZMod T)) (l) : 0 ≤ r j l := by
    cases j
    · exact hb _ _
    · exact hs _ _ _
  have ho (j : Option (ZMod T)) (l) : r j l ≤ r none l := by
    cases j
    · exact le_rfl
    · exact hu _ _ _
  obtain ⟨a,ha⟩ := BondReflection.restore volume (spatial e s)
    (fun j => temporalKernel e 0 (r j)) hT none
    (fun j => temporal_positive e 0 (hr j)) (fun j => temporal_order e 0 (hr j) (ho j)) id some
  refine ⟨a,?_⟩
  rw [mass_split, mass_split]
  simp only [spatial_restored,electric_restored]
  exact ha


def fill (B : Target) (D : Finset Axis) (s : Strength X) (c : X → X) : Strength X :=
  fun x i j => if i ∈ D ∨ j ∈ D then B i j else s (c x) i j

omit [AddCommGroup X] [Fintype X] in
theorem fill_symm {B : Target} {s : Strength X} (hB : ∀ i j, B j i = B i j)
    (hs : ∀ x i j, s x j i = s x i j) (D : Finset Axis) (c : X → X) (x i j) :
    fill B D s c x j i = fill B D s c x i j := by
  unfold fill
  simp only [hB i j,hs (c x) i j,or_comm]

omit [AddCommGroup X] [Fintype X] in
theorem fill_insert (B : Target) (d : Axis) (D : Finset Axis) (s : Strength X) (c f : X → X) :
    fill B {d} (fill B D s c) f = fill B (insert d D) s (c ∘ f) := by
  funext x i j
  simp only [fill,mem_singleton,mem_insert,Function.comp_apply]
  split_ifs <;> first | rfl | tauto

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]

theorem restore_axis (d : Axis) (hd : Even (n d)) {B : Target} {s : Strength (Box n)}
    (hB : ∀ i j, B j i = B i j) (hs : ∀ x i j, s x j i = s x i j)
    (hb : ∀ i j, 0 ≤ B i j) (hl : ∀ x i j, 0 ≤ s x i j)
    (hu : ∀ x i j, s x i j ≤ B i j) :
    ∃ c : Box n → Box n, mass (unit n) s ≤ mass (unit n) (fill B {d} s c) := by
  let p := Equiv.swap 0 d
  let r (j : Fin 3) := n (p j.succ)
  have hp : p 0 = d := by simp [p]
  have ht : ∀ j, shape (n d) r j = n (p j) := by
    intro j
    cases j using Fin.cases
    · simp [shape,hp]
    · rfl
  let h : Hypercubic4 := ⟨p,fun _ => false⟩
  let q := (join (n d) r).trans (motion h ht 0)
  have hq : Respects h (frame (basis r) (n d)) (unit n) q := by
    intro x a
    have ha : letter straight a = a := by
      simp [letter,straight]
    simp only [q,Equiv.trans_apply,join_respects r x a,ha,motion_respects h ht 0 _ _]
  let b (i j) := B (p i) (p j)
  let u (x i j) := s (q x) (p i) (p j)
  obtain ⟨a,ha⟩ := restore_time (basis r) hd (B := b) (s := u)
    (fun _ _ => hb _ _) (fun _ _ _ => hl _ _ _) (fun _ _ _ => hu _ _ _)
  let c (y) := q (a (q.symm y).1,(q.symm y).2)
  have he : (fun x i j => fill B {d} s c (q x) (p i) (p j)) = restored b u a := by
    funext x i j
    simp only [fill,mem_singleton,← hp,p.apply_eq_iff_eq,restored,b,u,c,Equiv.symm_apply_apply]
  refine ⟨c,?_⟩
  rw [change_frame (p := p) hq hs,change_frame (p := p) hq (fill_symm hB hs {d} c),he]
  exact ha


/-- Restore all planes touching the chosen even axes, without reducing the
normalized mass. No requirement is made on the periods of the other axes. -/
theorem restore_axes (D : Finset Axis) (hd : ∀ i ∈ D, Even (n i))
    {B : Target} {s : Strength (Box n)}
    (hB : ∀ i j, B j i = B i j) (hs : ∀ x i j, s x j i = s x i j)
    (hb : ∀ i j, 0 ≤ B i j) (hl : ∀ x i j, 0 ≤ s x i j)
    (hu : ∀ x i j, s x i j ≤ B i j) :
    ∃ c : Box n → Box n, mass (unit n) s ≤ mass (unit n) (fill B D s c) := by
  induction D using Finset.induction_on with
  | empty =>
    have he : fill B ∅ s id = s := by funext x i j; simp [fill]
    exact ⟨id,by rw [he]⟩
  | @insert d D _ ih =>
    obtain ⟨c,hc⟩ := ih (fun i hi => hd i (mem_insert_of_mem hi))
    have hlo (x i j) : 0 ≤ fill B D s c x i j := by
      unfold fill
      split
      · exact hb _ _
      · exact hl _ _ _
    have hup (x i j) : fill B D s c x i j ≤ B i j := by
      unfold fill
      split
      · exact le_rfl
      · exact hu _ _ _
    obtain ⟨f,hf⟩ := restore_axis d (hd d (mem_insert_self _ _))
      hB (fill_symm hB hs D c) hb hlo hup
    rw [fill_insert] at hf
    exact ⟨c ∘ f,hc.trans hf⟩

/-- Comparison with an anisotropic translation-invariant target. An
individual plaquette can have strength zero anywhere in the box. -/
theorem mass_le (hn : ∀ i, Even (n i)) {B : Target} {s : Strength (Box n)}
    (hB : ∀ i j, B j i = B i j) (hs : ∀ x i j, s x j i = s x i j)
    (hb : ∀ i j, 0 ≤ B i j) (hl : ∀ x i j, 0 ≤ s x i j)
    (hu : ∀ x i j, s x i j ≤ B i j) :
    mass (unit n) s ≤ mass (unit n) (fun _ => B) := by
  obtain ⟨c,hc⟩ := restore_axes univ (fun i _ => hn i) hB hs hb hl hu
  have he : fill B univ s c = fun _ => B := by funext x i j; simp [fill]
  rwa [he] at hc

end Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace.BondComparison
