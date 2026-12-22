import Mettapedia.QuantumTheory.YangMills.WilsonHaarVolume

/-!
# Gauge directions on either side of an observation

Joining components along observed links gives independent Haar
coordinates. Once the observations are set to the identity, the
remaining component rotations give the complementary coordinates.
Their combined count does not depend on the shape or connectivity
of the observed set.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open SU2CenteredBlock.Tree (Edge tip)
open Wall (Config)
open WilsonPinnedIntegral (average average_nested average_local pin pinMap)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]

def Glued (T : Finset (Edge n)) (f : Box n → Box n) :=
  ∀ e ∈ T, f e.1 = f (tip e)

def count (f : Box n → Box n) := (univ.image f).card

private theorem constant {f : Box n → Box n} (hf : Glued univ f) (x : Box n) :
    f x = f 0 := by
  induction x using WellFounded.induction (measure Tree.height).wf with
  | h x ih =>
    by_cases h : x = 0
    · rw [h]
    have he := hf (Tree.incoming x) (mem_univ _)
    rw [Tree.tip_incoming] at he
    exact he.symm.trans (ih _ (Tree.lower x _ (Tree.active h)))

theorem count_one {f : Box n → Box n} (hf : Glued univ f) : count f = 1 := by
  have he : f = fun _ => f 0 := funext (constant hf)
  rw [count,he,image_const univ_nonempty,card_singleton]

/-- Add only edges that join different components until every edge of
the target has endpoints in one component. The predicate is propagated
solely at the joining edges. -/
theorem grow {A B : Finset (Edge n)} (hs : A ⊆ B)
    {Q : Finset (Edge n) → Prop} (hq : Q A)
    (step : ∀ R, Q R → ∀ f, Glued R f → ∀ i, f i.1 ≠ f (tip i) → Q (insert i R))
    (f : Box n → Box n) (hf : Glued A f) :
    ∃ R, A ⊆ R ∧ R ⊆ B ∧ Q R ∧ ∃ g, Glued B g ∧ A.card + count f ≤ R.card + count g := by
  let C := (univ : Finset (Finset (Edge n))).filter fun R => A ⊆ R ∧ R ⊆ B ∧ Q R ∧
    ∃ g, Glued R g ∧ A.card + count f ≤ R.card + count g
  have hm : A ∈ C := mem_filter.mpr ⟨mem_univ _,Subset.rfl,hs,hq,f,hf,le_rfl⟩
  obtain ⟨R,hr,hmax⟩ := C.exists_max_image Finset.card ⟨A,hm⟩
  obtain ⟨ha,hb,hQ,g,hg,hc⟩ := (mem_filter.mp hr).2
  refine ⟨R,ha,hb,hQ,g,?_,hc⟩
  intro i hi
  by_contra he
  have hn : i ∉ R := fun h => he (hg i h)
  let a := g i.1
  let b := g (tip i)
  let h (z : Box n) := if z = b then a else z
  have hnew : Glued (insert i R) (h ∘ g) := by
    intro e hh
    rcases mem_insert.mp hh with rfl|hr'
    · simp [h,a,b,he]
    · exact congrArg h (hg e hr')
  have hh : count g ≤ count (h ∘ g) + 1 := by
    have hu : univ.image g ⊆ insert b (univ.image (h ∘ g)) := by
      intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      by_cases hx : g x = b
      · exact mem_insert.mpr (.inl hx)
      · exact mem_insert.mpr (.inr (mem_image.mpr ⟨x,mem_univ _,by simp [h,hx]⟩))
    exact (card_le_card hu).trans (card_insert_le _ _)
  have he' : insert i R ∈ C := mem_filter.mpr ⟨mem_univ _,ha.trans (subset_insert _ _),
    insert_subset hi hb,step R hQ g hg i he,h ∘ g,hnew,by rw [card_insert_of_notMem hn]; omega⟩
  have := hmax _ he'
  rw [card_insert_of_notMem hn] at this
  omega

def partialMass (S : Finset (Edge n)) (W : C(Config n, ℝ)) := average volume S W

theorem partial_apply (S : Finset (Edge n)) (W : C(Config n, ℝ)) (U : Config n) :
    partialMass S W U = ∫ V : Config n, W (pin S U V) := by
  rw [volume_pi]
  rfl

variable {W : C(Config n, ℝ)}

theorem partial_pos (S : Finset (Edge n)) (hw : ∀ U, 0 < W U) :
    ∀ U, 0 < partialMass S W U := WilsonPinnedIntegral.average_pos _ _ _ hw

theorem partial_invariant (S : Finset (Edge n)) (hg : Invariant W) :
    Invariant (partialMass S W) := by
  intro g U
  have hm : MeasurePreserving (gauge (unit n) g) (volume : Measure (Config n)) volume :=
    measurePreserving_pi (fun _ => (volume : Measure SU2)) (fun _ => volume)
      (fun l => (measurePreserving_mul_right volume _).comp (measurePreserving_mul_left volume _))
  have hc : Continuous (pin S (gauge (unit n) g U) : Config n → Config n) :=
    (pinMap S).continuous.comp (continuous_const.prodMk continuous_id)
  have he (V : Config n) :
      pin S (gauge (unit n) g U) (gauge (unit n) g V) = gauge (unit n) g (pin S U V) := by
    funext l
    by_cases h : l ∈ S <;> simp [CenteredWords.gauge,pin,h]
  have hi := integral_map_of_stronglyMeasurable (μ := (volume : Measure (Config n)))
    hm.measurable (W.continuous.comp hc).stronglyMeasurable
  rw [hm.map_eq] at hi
  rw [partial_apply,partial_apply]
  refine hi.trans (integral_congr_ae (ae_of_all _ fun V => ?_))
  exact (congrArg W (he V)).trans (hg _ _)

variable {T : Finset (Edge n)} {f : Box n → Box n} {i : Edge n}

omit [∀ i, NeZero (n i)] in
theorem join_gauge (hf : Glued T f) (hi : f i.1 ≠ f (tip i))
    {U : Config n} (hu : ∀ l ∈ T, U l = 1) :
    ∃ g, ∀ e ∈ insert i T, gauge (unit n) g U e = 1 := by
  let g (x) := if f x = f (tip i) then U i else 1
  refine ⟨g,fun e he => ?_⟩
  change g e.1 * U e * (g (tip e))⁻¹ = 1
  rcases mem_insert.mp he with rfl|h
  · simp [g,hi]
  · simp [hu _ h,show g e.1 = g (tip e) from by simp [g,hf _ h]]

theorem partial_join (hg : Invariant W) (hf : Glued T f) (hi : f i.1 ≠ f (tip i)) :
    partialMass (insert i T) W 1 = partialMass T W 1 := by
  let R := insert i T
  have hu (U : Config n) : partialMass R W (pin T 1 U) = partialMass R W 1 := by
    obtain ⟨g,hg'⟩ := join_gauge hf hi (U := pin T 1 U) (fun l h => by simp [pin,h])
    rw [← partial_invariant R hg g (pin T 1 U)]
    exact average_local _ _ _ _ _ hg'
  have he : partialMass T (partialMass R W) = partialMass T W :=
    average_nested _ (subset_insert _ _) W
  rw [← he,partial_apply T]
  simp_rw [hu]
  simp [R]

def CanFix (T : Finset (Edge n)) := ∀ U : Config n, ∃ g, ∀ e ∈ T, gauge (unit n) g U e = 1

omit [∀ i, NeZero (n i)] in
theorem CanFix.join (h : CanFix T) (hf : Glued T f) (hi : f i.1 ≠ f (tip i)) :
    CanFix (insert i T) := by
  intro U
  obtain ⟨g,hg⟩ := h U
  obtain ⟨r,hr⟩ := join_gauge hf hi hg
  refine ⟨r*g,fun e he => ?_⟩
  simpa only [CenteredWords.gauge,Pi.mul_apply,mul_inv_rev,mul_assoc] using hr e he

/-- The two marginal equalities involve different weights. Thus one may
tilt the visible comparison without tilting the reference at identity. -/
theorem split_observation (S : Finset (Edge n)) {Z : C(Config n,ℝ)} (hw : Invariant W)
    (hz : Invariant Z) :
    ∃ A B, A ⊆ S ∧ S ⊆ B ∧
      (S \ A).card + Bᶜ.card ≤ 3 * Fintype.card (Box n) + 1 ∧
      (∀ U, partialMass A Z U = ∫ V, Z V) ∧ partialMass B W 1 = partialMass S W 1 := by
  let Q (R : Finset (Edge n)) := CanFix R ∧ partialMass R Z 1 = partialMass ∅ Z 1
  have hq : Q ∅ := ⟨fun _ => ⟨1,by simp⟩,rfl⟩
  have hc : Glued (∅ : Finset (Edge n)) id := by simp [Glued]
  obtain ⟨A,_,ha,⟨hfix,hv⟩,f,hf,hm⟩ := grow (empty_subset S) hq
    (fun R h _ hu _ hi => ⟨h.1.join hu hi,(partial_join hz hu hi).trans h.2⟩) id hc
  obtain ⟨B,hb,_,hB,g,hg,hC⟩ := grow (subset_univ S)
    (Q := fun R => partialMass R W 1 = partialMass S W 1) rfl
    (fun R h _ hu _ hi => (partial_join hw hu hi).trans h) f hf
  refine ⟨A,B,ha,hb,?_,?_,hB⟩
  · rw [count_one hg] at hC
    rw [show count (id : Box n → Box n) = Fintype.card (Box n) by simp [count],
      card_empty] at hm
    rw [card_sdiff_of_subset ha,card_compl,Fintype.card_prod,
      show Fintype.card Axis = 4 from by decide]
    have hn := card_le_univ B
    rw [Fintype.card_prod,show Fintype.card Axis = 4 from by decide] at hn
    have := card_le_card ha
    omega
  · intro U
    obtain ⟨r,hr⟩ := hfix U
    rw [← partial_invariant A hz r U]
    refine (average_local _ _ _ _ _ hr).trans (hv.trans ?_)
    rw [partial_apply]
    have he (V : Config n) : pin ∅ 1 V = V := by ext; simp [pin]
    simp_rw [he]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume
