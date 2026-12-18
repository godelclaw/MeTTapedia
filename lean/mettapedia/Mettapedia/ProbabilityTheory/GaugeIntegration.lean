import Mettapedia.ProbabilityTheory.TriangularTransport
import Mathlib.MeasureTheory.Group.Prod

/-!
# Gauge integration with fixed boundary vertices

For a finite set of links, each endpoint is either a gauge variable
or a fixed boundary vertex. A forest chooses a link to a strictly lower
level or to the boundary for each variable. Either orientation is allowed.

Under product Haar measure, changing from the forest links to site
variables preserves measure, including in the presence of arbitrary
fixed link offsets. This gives the same integral on any two forest
sections. The argument works with infinite Haar mass by inserting one
integrable density on the forest coordinates.
-/

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal
noncomputable section
namespace Mettapedia.ProbabilityTheory.GaugeIntegration

structure Ends (E I : Type*) where
  src : E → Option I
  dst : E → Option I

variable {E I J K G : Type*} {D : Ends E I}

/-- The two summands enumerate marked and free links. All fixed endpoints
are represented by the same value `none` since their gauge multiplier is one. -/
structure Forest (D : Ends E I) (J : Type*) where
  edge : I ⊕ J ≃ E
  rank : I → ℕ
  up : I → Option I
  lower : ∀ i j, up i = some j → rank j < rank i
  sides : ∀ i, let e := edge (.inl i)
               (D.src e = some i ∧ D.dst e = up i) ∨ (D.src e = up i ∧ D.dst e = some i)

variable [Group G]

@[to_additive siteAdd]
def site (g : I → G) : Option I → G
  | none => 1
  | some i => g i

@[to_additive Ends.shift]
def Ends.act (D : Ends E I) (g : I → G) (x : E → G) (e : E) :=
  site g (D.src e) * x e * (site g (D.dst e))⁻¹

@[to_additive (attr := fun_prop) measurable_siteAdd]
lemma measurable_site [MeasurableSpace G] (i : Option I) : Measurable fun g : I → G => site g i := by
  cases i
  · exact measurable_const
  · exact measurable_pi_apply _

@[to_additive (attr := fun_prop) Ends.measurable_shift]
lemma Ends.measurable_act [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (D : Ends E I) :
    Measurable fun p : (I → G) × (E → G) => D.act p.1 p.2 := by
  unfold Ends.act
  fun_prop

namespace Forest

variable (T : Forest D J)

@[to_additive fixAdd]
def fix (y : J → G) (e : E) := Sum.elim (fun _ => 1) y (T.edge.symm e)

@[to_additive (attr := simp) fixAdd_marked]
lemma fix_marked (y : J → G) (i : I) : T.fix y (T.edge (.inl i)) = 1 := by simp [fix]

@[to_additive (attr := simp) fixAdd_free]
lemma fix_free (y : J → G) (j : J) : T.fix y (T.edge (.inr j)) = y j := by simp [fix]

@[to_additive (attr := fun_prop) measurable_fixAdd]
lemma measurable_fix [MeasurableSpace G] : Measurable (T.fix (G := G)) := by
  apply measurable_pi_lambda
  intro e
  unfold fix
  cases T.edge.symm e
  · exact measurable_const
  · exact measurable_pi_apply _

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [Fintype I]
variable (μ : Measure G) [SigmaFinite μ] [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
    [IsInvInvariant μ]

abbrev law (A : Type*) [Fintype A] := Measure.pi fun _ : A => μ

/-- Site variables give independent Haar coordinates on the marked
links, also when starting from any fixed configuration. -/
@[to_additive markedAdd]
theorem marked (x : E → G) :
    MeasurePreserving (fun g i => D.act g x (T.edge (.inl i))) (law μ I) (law μ I) := by
  classical
  let a := fun i => x (T.edge (.inl i))
  let f (i : I) (g : I → G) (u : G) :=
    if D.src (T.edge (.inl i)) = some i then u * a i * (site g (T.up i))⁻¹
    else site g (T.up i) * a i * u⁻¹
  have he : (fun g i => D.act g x (T.edge (.inl i))) = fun g i => f i g (g i) := by
    funext g i
    unfold f Ends.act
    rcases T.sides i with ⟨hl,hr⟩|⟨hl,hr⟩
    · rw [hl,hr,ite_eq_left rfl]
      rfl
    · have h : T.up i ≠ some i := fun e => (T.lower i i e).false
      rw [hl,hr,ite_eq_right h]
      rfl
  rw [he]
  refine measurePreserving_triangular _ T.rank f ?_ ?_ ?_
  · intro i
    unfold f
    split <;> fun_prop
  · intro i g h he
    have hu : site g (T.up i) = site h (T.up i) := by
      cases eq : T.up i with
      | none => rfl
      | some j => exact he j (T.lower i j eq)
    simp only [f,hu]
  · intro i g
    unfold f
    split
    · exact (measurePreserving_mul_right μ _).comp (measurePreserving_mul_right μ _)
    · exact (measurePreserving_mul_left μ _).comp (measurePreserving_inv μ)

variable [Fintype E] [Fintype J]

/-- A full change of variables, including all unmarked links. -/
@[to_additive chartAdd]
theorem chart :
    MeasurePreserving (fun p : (I → G) × (J → G) => D.act p.1 (T.fix p.2))
      ((law μ I).prod (law μ J)) (law μ E) := by
  let a (g : I → G) (i : I) := D.act g (fun _ => 1) (T.edge (.inl i))
  let b (g : I → G) (y : J → G) (j : J) := D.act g (T.fix y) (T.edge (.inr j))
  have hm : Measurable (Function.uncurry b) := by
    apply measurable_pi_lambda
    intro j
    exact (measurable_pi_apply _).comp (D.measurable_act.comp
      (measurable_fst.prodMk (T.measurable_fix.comp measurable_snd)))
  have hb (g : I → G) : MeasurePreserving (b g) (law μ J) (law μ J) := by
    simp only [b, Ends.act, fix_free]
    exact measurePreserving_pi (fun _ => μ) (fun _ => μ)
      (fun j => (measurePreserving_mul_right μ _).comp (measurePreserving_mul_left μ _))
  have hp : MeasurePreserving (fun p => (a p.1, b p.1 p.2))
      ((law μ I).prod (law μ J)) ((law μ I).prod (law μ J)) :=
    (T.marked μ (fun _ => 1)).skew_product hm (Filter.Eventually.of_forall fun g => (hb g).map_eq)
  have hc := (measurePreserving_piCongrLeft (fun _ => μ) T.edge).comp
    ((measurePreserving_sumPiEquivProdPi_symm (fun _ => μ)).comp hp)
  convert hc using 1
  funext p e
  obtain ⟨i,rfl⟩ := T.edge.surjective e
  simp only [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  cases i with
  | inl i =>
    change D.act _ _ _ = D.act p.1 (fun _ => 1) _
    simp only [Ends.act, fix_marked]
  | inr j => rfl

/-- Insert an integrable gauge density before choosing the section.
It need only have unit mass along each orbit. -/
@[to_additive insertAdd]
theorem insert (F w : (E → G) → ℝ≥0∞) (hf : Measurable F) (hw : Measurable w)
    (inv : ∀ g x, F (D.act g x) = F x)
    (mass : ∀ x, (∫⁻ g, w (D.act g x) ∂law μ I) = 1) :
    (∫⁻ y, F (T.fix y) ∂law μ J) = ∫⁻ x, w x * F x ∂law μ E := by
  have hh : Measurable (fun x => w x * F x) := hw.mul hf
  rw [← (T.chart μ).lintegral_comp hh]
  refine Eq.trans ?_ (lintegral_prod_symm _
    (hh.comp (T.chart μ).measurable).aemeasurable).symm
  refine lintegral_congr fun y => ?_
  simp only [Function.comp_apply, inv]
  have hw' : Measurable fun g => w (D.act g (T.fix y)) :=
    hw.comp (D.measurable_act.comp (measurable_id.prodMk measurable_const))
  rw [lintegral_mul_const _ hw', mass, one_mul]

/-- Integrating with two different choices of rooted forest gives
identical nonnegative integrals, including for noncompact groups.
The common gauge group can have infinite total mass. -/
@[to_additive changeAdd]
theorem change [Fintype K] (S : Forest D K) [NeZero μ]
    (F : (E → G) → ℝ≥0∞) (hf : Measurable F)
    (inv : ∀ g x, F (D.act g x) = F x) :
    (∫⁻ y, F (T.fix y) ∂law μ J) = ∫⁻ z, F (S.fix z) ∂law μ K := by
  have hn : 0 < law μ I Set.univ := by
    rw [law, Measure.pi_univ]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ =>
      (measure_univ_pos.mpr (NeZero.ne μ)).ne')
  obtain ⟨s,hs,_,hp,ht⟩ := Measure.exists_subset_measure_lt_top MeasurableSet.univ hn
  let w₀ : (I → G) → ℝ≥0∞ := s.indicator fun _ => (law μ I s)⁻¹
  have hw₀ : Measurable w₀ := measurable_const.indicator hs
  have ha : (∫⁻ g, w₀ g ∂law μ I) = 1 := by
    unfold w₀
    rw [lintegral_indicator hs, setLIntegral_const, ENNReal.inv_mul_cancel hp.ne' ht.ne]
  let w (x : E → G) := w₀ (fun i => x (T.edge (.inl i)))
  have hw : Measurable w := hw₀.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  have he (x : E → G) : (∫⁻ g, w (D.act g x) ∂law μ I) = 1 :=
    ((T.marked μ x).lintegral_comp hw₀).trans ha
  exact (T.insert μ F w hf hw inv he).trans (S.insert μ F w hf hw inv he).symm

variable {A B C L N : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype L] [Fintype N]

def join (x : A → G) (y : B → G) := Sum.elim x y

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] [IsMulLeftInvariant μ]
    [IsMulRightInvariant μ] [IsInvInvariant μ] in
private lemma split (F : (A ⊕ B → G) → ℝ≥0∞) (hf : Measurable F) :
    (∫⁻ v, F v ∂law μ (A ⊕ B)) = ∫⁻ x, ∫⁻ y, F (join x y) ∂law μ B ∂law μ A := by
  have he := measurePreserving_sumPiEquivProdPi_symm (fun _ : A ⊕ B => μ)
  rw [← he.lintegral_comp hf]
  exact lintegral_prod _ (hf.comp he.measurable).aemeasurable

/-- Two evaluations of a common joint integral. In the first forest the
free coordinates are exterior variables, incoming interior variables
and a normalized sequence of interior transitions. In the second they
are the internal terminal variables and the free history at fixed terminal
data. The constants for integrating the two interiors are retained. -/
@[to_additive exteriorAdd]
theorem exterior [NeZero μ]
    (P : Forest D (A ⊕ B ⊕ C)) (Q : Forest D (L ⊕ N))
    (F : (E → G) → ℝ≥0∞) (hf : Measurable F)
    (inv : ∀ g x, F (D.act g x) = F x)
    (w a : (A → G) → ℝ≥0∞) (u : (A → G) → (B → G) → ℝ≥0∞)
    (p : (A → G) → (B → G) → (C → G) → ℝ≥0∞)
    (v : (L → G) → ℝ≥0∞) (c d Z b : ℝ≥0∞)
    (hw : Measurable w) (ha : Measurable a)
    (hu : ∀ x, Measurable (u x)) (hp : ∀ x y, Measurable (p x y))
    (hv : Measurable v)
    (fac : ∀ x y z, F (P.fix (join x (join y z))) = w x * u x y * p x y z)
    (forward : ∀ x y, (∫⁻ z, p x y z ∂law μ C) = 1)
    (incoming : ∀ x, (∫⁻ y, u x y ∂law μ B) = c * a x)
    (full : ∀ l, (∫⁻ n, F (Q.fix (join l n)) ∂law μ N) = Z * v l)
    (terminal : (∫⁻ l, v l ∂law μ L) = d * b) :
    c * (∫⁻ x, w x * a x ∂law μ A) = Z * (d * b) := by
  have h := P.change μ Q F hf inv
  rw [split μ (fun y => F (P.fix y)) (hf.comp P.measurable_fix),
    split μ (fun y => F (Q.fix y)) (hf.comp Q.measurable_fix)] at h
  simp_rw [full] at h
  rw [lintegral_const_mul _ hv, terminal] at h
  refine Eq.trans ?_ h
  rw [← lintegral_const_mul _ (f := fun x => w x * a x) (hw.mul ha)]
  refine lintegral_congr fun x => ?_
  have hj : Measurable (join (B := B ⊕ C) x) :=
    (MeasurableEquiv.sumPiEquivProdPi _).symm.measurable.comp
      (measurable_const.prodMk measurable_id)
  rw [split μ (fun y => F (P.fix (join x y))) (hf.comp (P.measurable_fix.comp hj))]
  simp_rw [fac, lintegral_const_mul _ (hp x _), forward, mul_one]
  rw [lintegral_const_mul _ (hu x), incoming, mul_left_comm]

end Forest
end Mettapedia.ProbabilityTheory.GaugeIntegration
