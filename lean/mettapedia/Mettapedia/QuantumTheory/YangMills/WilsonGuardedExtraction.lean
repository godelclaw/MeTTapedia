import Mettapedia.QuantumTheory.YangMills.WilsonAffineExtraction
import Mettapedia.QuantumTheory.YangMills.RegularBlockIntegration

/-!
# Extraction across changes of the regular domain

The original test may read fewer links than the new one. The local
curvature term can use a third test shared by several labels. Keep the
exact difference as a signed exponential correction on failed tests.
-/

noncomputable section
set_option autoImplicit false
open scoped Quaternion ContDiff Classical
open Finset

namespace Mettapedia.QuantumTheory.YangMills.WilsonGuardedExtraction

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates WilsonCurvatureChart WilsonAffineExtraction
open StrongCouplingCrossing (Plane holonomy)
open Mettapedia.Analysis.QuadraticExtraction (quadratic)
open Mettapedia.Combinatorics.PolymerGas CoverBox

variable {α : Type*} [Fintype α]

abbrev Config (α : Type*) := α → SU2

/-- All labels can use the same parameter space. A single rotation
with weighted projections tests the full curvature Hessian. -/
structure Trial (α : Type*) [Fintype α] where
  U : Config α
  word : List (α → (α → Vector) →L[ℝ] Vector)
  k : ℕ

namespace Trial

def chart (T : Trial α) := rotate T.U T.word

def cost (T : Trial α) (G : Config α → ℝ) :=
  ‖iteratedFDeriv ℝ T.k (G ∘ T.chart) 0‖

def admissible (T : Trial α) (P : Patch α) (t : ℝ) (D : Set (Config α)) :=
  T.U ∈ D ∧ T.k ≤ 5 ∧ T.word.length ≤ 5 ∧
    ∀ a L, L ∈ T.word → ‖L a‖ ≤ P.weight t a

def sample (U : Config α) : Trial α := ⟨U,[],0⟩

def origin (P : Patch α) (t : ℝ) : Trial α := ⟨1,[letter (P.weight t)],2⟩

@[simp] theorem sample_cost (G : Config α → ℝ) (U) : (sample U).cost G = ‖G U‖ := by
  rw [cost,show (sample U).k = 0 from rfl,norm_iteratedFDeriv_zero]
  rfl

@[simp] theorem origin_cost (G : Config α → ℝ) (P : Patch α) (t : ℝ) :
    (origin P t).cost G = ‖iteratedFDeriv ℝ 2 (G ∘ angle (P.weight t)) 0‖ := by
  have he : (origin P t).chart = angle (P.weight t) := by
    funext x a
    simp [origin,chart,rotate,angle,letter]
  rw [cost,he]; rfl

theorem origin_admissible (P : Patch α) {t : ℝ} (ht : 0 < t)
    {D : Set (Config α)} (h : 1 ∈ D) :
    (origin P t).admissible P t D := by
  refine ⟨h,by simp [origin],by simp [origin],?_⟩
  intro a L hL
  simp only [origin,List.mem_singleton] at hL
  rw [hL]
  exact (letter_bound _ _).trans_eq (by rw [Real.norm_eq_abs,abs_of_pos (P.weight_pos ht a)])

end Trial

variable {P : Patch α} {G : Config α → ℝ} {C t : ℝ} {D : Set (Config α)}

def Budget (P : Patch α) (t : ℝ) (D : Set (Config α)) (G : Config α → ℝ) (C : ℝ) : Prop :=
  ∀ T : Trial α, T.admissible P t D → T.cost G ≤ C

theorem Budget.value (h : Budget P t D G C) {U : Config α} (hu : U ∈ D) : ‖G U‖ ≤ C := by
  rw [← Trial.sample_cost]
  exact h _ ⟨hu,by simp [Trial.sample],by simp [Trial.sample],by simp [Trial.sample]⟩

theorem Budget.hessian (h : Budget P t D G C) (ht : 0 < t) (h1 : 1 ∈ D) :
    ‖iteratedFDeriv ℝ 2 (G ∘ angle (P.weight t)) 0‖ ≤ C := by
  rw [← Trial.origin_cost]
  exact h _ (Trial.origin_admissible P ht h1)

/-- Set the switch to false for a support with no common lift. -/
def coefficient (P : Patch α) (t : ℝ) (take : Bool) (G : Config α → ℝ) :
    Forms →L[ℝ] Forms →L[ℝ] ℝ :=
  if take then P.kinetic t G else 0

def localTerm (P : Patch α) (t : ℝ) (take : Bool) (G : Config α → ℝ) :=
  quadratic (coefficient P t take G) (face P.read)

def rest (P : Patch α) (t : ℝ) (take : Bool) (G : Config α → ℝ) (U : Config α) :=
  G U - G 1 - localTerm P t take G U

@[simp] theorem rest_true (P : Patch α) (t : ℝ) (G : Config α → ℝ) :
    rest P t true G = P.extracted t G := rfl

@[simp] theorem rest_false (P : Patch α) (t : ℝ) (G : Config α → ℝ) (U : Config α) :
    rest P t false G U = G U - G 1 := by simp [rest,localTerm,quadratic,coefficient]

def Good (P : Patch α) (t : ℝ) (U : Config α) :=
  ∀ p, ‖quaternion (holonomy (U ∘ P.read p)) - 1‖ ≤ t

def costFactor : ℝ := 2+8*160^5

theorem Budget.coefficient_bound (h : Budget P t D G C) (ht : 0 < t) (h1 : 1 ∈ D)
    (take : Bool) : ‖coefficient P t take G‖ ≤ 16*C/t^2 := by
  have hh := P.kinetic_bound ht (h.hessian ht h1)
  cases take
  · rw [coefficient,ite_eq_right (by decide : ¬ false = true)]
    exact (norm_zero (E := Forms →L[ℝ] Forms →L[ℝ] ℝ)).le.trans ((norm_nonneg (P.kinetic t G)).trans hh)
  · exact hh

theorem Budget.local_bound (h : Budget P t D G C) (ht : 0 < t) (h1 : 1 ∈ D)
    (take : Bool) {U : Config α} (hu : Good P t U) :
    ‖localTerm P t take G U‖ ≤ 8*C := by
  let B := coefficient P t take G
  let k := face P.read U
  have hc := (norm_nonneg _).trans (h.value h1)
  have he : ‖k‖ ≤ t := norm_face U _ ht.le hu
  have hb : ‖B k k‖ ≤ 16*C/t^2 * t * t :=
    ((B k).le_of_opNorm_le (B.le_of_opNorm_le (h.coefficient_bound ht h1 take) k) k).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) he (norm_nonneg _) (by positivity))
  change ‖(1/2:ℝ) * B k k‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by field_simp; ring)


theorem Budget.remainder (h : Budget P t D G C) (ht : 0 < t) (ht' : t ≤ 1) (h1 : 1 ∈ D)
    (take : Bool) {D' : Set (Config α)} (hd : D' ⊆ D) (hg : ∀ U ∈ D', Good P t U)
    (hs : ∀ T : Trial α, T.admissible P t D' → ContDiff ℝ 5 (G ∘ T.chart)) :
    Budget P t D' (rest P t take G) (costFactor*C) := by
  intro T hT
  have hh := h T ⟨hd hT.1,hT.2⟩
  refine WilsonCurvatureChart.remove T.U P.read T.word ht ht' hT.2.2.1 (hg _ hT.1) ?_
    (h.value h1) (hs T hT) (h.coefficient_bound ht h1 take) hT.2.1 hh
  intro i j L hL
  exact (hT.2.2.2 _ L hL).trans ((Real.le_norm_self _).trans (P.local_weight ht i j))

/-- The extra exponent in the density. A contribution G to the
negative logarithm has sign -G on the original test. -/
def correction (P : Patch α) (t : ℝ) (take : Bool) (G : Config α → ℝ)
    (D D' A : Set (Config α)) (U : Config α) : ℝ :=
  if U ∈ D' then 0 else
    G 1 + A.indicator (localTerm P t take G) U - D.indicator G U

theorem exponent (P : Patch α) (t : ℝ) (take : Bool) (G : Config α → ℝ)
    (D D' A : Set (Config α)) (hd : D' ⊆ D) (ha : D' ⊆ A) (U : Config α) :
    -(D.indicator G U) =
      -G 1 - A.indicator (localTerm P t take G) U - D'.indicator (rest P t take G) U +
        correction P t take G D D' A U := by
  by_cases hu : U ∈ D'
  · simp only [Set.indicator_of_mem,hu,hd hu,ha hu,correction,rest,↓reduceIte]; ring
  · rw [Set.indicator_of_notMem hu,correction,ite_eq_right hu]
    ring

theorem Budget.correction_bound (h : Budget P t D G C) (ht : 0 < t) (h1 : 1 ∈ D)
    (take : Bool) (D' A : Set (Config α)) (ha : ∀ U ∈ A, Good P t U) (U : Config α) :
    |correction P t take G D D' A U| ≤ 10*C := by
  have hc := (norm_nonneg _).trans (h.value h1)
  have he : ‖A.indicator (localTerm P t take G) U‖ ≤ 8*C := by
    by_cases hu : U ∈ A
    · rw [Set.indicator_of_mem hu]
      exact h.local_bound ht h1 take (ha U hu)
    rw [Set.indicator_of_notMem hu,norm_zero]
    positivity
  have hf : ‖D.indicator G U‖ ≤ C := by
    by_cases hu : U ∈ D
    · rw [Set.indicator_of_mem hu]
      exact h.value hu
    rw [Set.indicator_of_notMem hu,norm_zero]
    exact hc
  rw [← Real.norm_eq_abs,correction]
  split
  · rw [norm_zero]; positivity
  refine (norm_sub_le ..).trans ?_
  simpa only [show C+8*C+C=10*C by ring] using
    add_le_add ((norm_add_le ..).trans (add_le_add (h.value h1) he)) hf


section Independent

variable {I X : Type*} {R : ℝ}

/-- The sum of independent suprema has the same bound as the tests
with a different choice for every term. The supremum need not be
attained and no common maximizing field is used. -/
private theorem independent (Z : I → Type*) [∀ i, Nonempty (Z i)]
    (v : ∀ i, Z i → ℝ) (w : I → ℝ) (hw : ∀ i, 0 < w i) (J : Finset I)
    (h : ∀ z : ∀ i, Z i, ∑ i ∈ J, w i * v i (z i) ≤ R) :
    ∑ i ∈ J, w i * (⨆ u, v i u) ≤ R := by
  induction J using Finset.induction_on generalizing R with
  | empty => exact h (fun i => Classical.arbitrary _)
  | @insert a J ha ih =>
    rw [sum_insert ha,← le_sub_iff_add_le,← le_div_iff₀' (hw a)]
    apply ciSup_le
    intro u
    rw [le_div_iff₀' (hw a),le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply ih
    intro z
    have hh := h (Function.update z a u)
    rw [sum_insert ha,Function.update_self,add_comm] at hh
    rw [le_sub_iff_add_le]
    refine le_trans (le_of_eq ?_) hh
    congr 1
    exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (show i ≠ a from fun h => ha (h ▸ hi))]

theorem envelopes (P : I → Patch α) (G : I → Config α → ℝ) (D : I → Set (Config α))
    (h1 : ∀ i, 1 ∈ D i) (ht : 0 < t)
    (root : I → X) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (test : ∀ x J, (∀ i ∈ J, root i = x) → ∀ T : I → Trial α,
      (∀ i ∈ J, (T i).admissible (P i) t (D i)) →
      ∑ i ∈ J, w i * (T i).cost (G i) ≤ R) :
    ∃ c : I → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, Budget (P i) t (D i) (G i) (c i)) ∧
      ∀ x J, (∀ i ∈ J, root i = x) → ∑ i ∈ J, w i * c i ≤ R := by
  let Z (i : I) := {T : Trial α // T.admissible (P i) t (D i)}
  let _ : ∀ i, Nonempty (Z i) := fun i =>
    ⟨⟨_,Trial.origin_admissible (P i) ht (h1 i)⟩⟩
  let v (i : I) (z : Z i) := z.val.cost (G i)
  let c (i : I) := ⨆ z, v i z
  have hb (i : I) : Budget (P i) t (D i) (G i) (c i) := by
    intro T hT
    refine le_ciSup (f := v i) ?_ (⟨T,hT⟩ : Z i)
    refine ⟨R/w i,?_⟩
    rintro _ ⟨z,rfl⟩
    rw [le_div_iff₀' (hw i)]
    simpa [v] using test (root i) {i} (by simp) (fun _ => z.val) (by simpa using z.2)
  refine ⟨c,fun i => (norm_nonneg _).trans ((hb i).value (h1 i)),hb,fun x J hJ => ?_⟩
  exact independent Z v w hw J fun z =>
    test x J hJ (fun i => (z i).val) fun i _ => (z i).property

end Independent


section Price

variable {I : Type*} {n : Fin 4 → ℕ} [∀ i, NeZero (n i)]
    {r : ℕ} {a R : ℝ} (root : I → Torus n) (X : I → Finset (Torus n))

def enlarge (i : I) := X i ∪ box 1 (root i)

private theorem more (hr : 0 < r) (ha : 0 ≤ a) (hx : ∀ i, root i ∈ X i)
    (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hh : ∀ z J, (∀ i ∈ J, root i = z) →
      ∑ i ∈ J, weight r a (X i) * c i ≤ R) :
    ∀ z J, (∀ i ∈ J, root i = z) →
      ∑ i ∈ J, weight r a (enlarge root X i) * c i ≤ Real.exp a * R := by
  intro z J hJ
  apply le_trans _ (mul_le_mul_of_nonneg_left (hh z J hJ) (Real.exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc, mul_comm (Real.exp a)]
  apply mul_le_mul_of_nonneg_right _ (hc _)
  have he : ¬ Disjoint (X i) (box 1 (root i)) :=
    not_disjoint_iff.mpr ⟨_,hx i,center 1 _⟩
  have hu : {root i} ∈ connectedPlaquettes (box r) := by
    simp only [connectedPlaquettes,mem_filter,mem_univ,true_and]
    rw [coe_singleton]
    exact SimpleGraph.Connected.of_subsingleton
  have hs : coverSize (box r) (box 1 (root i)) ≤ 1 :=
    (coverSize_le _ hu (by simpa using CoverBox.mono hr (root i))).trans_eq (card_singleton _)
  exact ((covers hr).exp_weight ha _ _ he).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right ha (by exact_mod_cast hs))) (Real.exp_pos _).le)

def hitFactor (r : ℕ) : ℝ := (5*(r:ℝ))^4 * shellCost 4 * 20

/-- Cost of the optional activities at a site. It includes a full
reserve for logarithmic regrouping at that site. -/
theorem hit (hr : 0 < r) (hR : 0 ≤ R) (hx : ∀ i, root i ∈ X i)
    (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hh : ∀ z J, (∀ i ∈ J, root i = z) →
      ∑ i ∈ J, weight r (a+2) (X i) * c i ≤ R)
    (L : Finset I) (y : Torus n) :
    ∑ i ∈ L with y ∈ X i,
      weight r a (X i) * (20*c i) * Real.exp ((X i).card * siteReserve 4 r) ≤
        hitFactor r * R := by
  let v (i : I) := weight r (a+1) (X i) * c i
  have hv (i) : 0 ≤ v i := mul_nonneg (Real.exp_pos _).le (hc i)
  have he : ∀ z J, (∀ i ∈ J, root i = z) →
      ∑ i ∈ J, Real.exp (coverSize (box r) (X i)) * v i ≤ R := by
    intro z J hJ
    refine le_trans (le_of_eq ?_) (hh z J hJ)
    apply sum_congr rfl
    intro i _
    unfold v weight
    rw [← mul_assoc,← Real.exp_add]
    congr 2
    ring
  refine le_trans ?_ (anchored_hit hr L root X (fun i _ => hx i) v (fun i => 20*v i)
    hR (by norm_num : (0:ℝ) ≤ 20) he (fun i _ =>
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
        (Real.one_le_exp (by positivity))) (hv i)) y)
  apply sum_le_sum
  intro i _
  have hs : ((X i).card:ℝ) * siteReserve 4 r ≤ coverSize (box r) (X i) := by
    rw [siteReserve,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact_mod_cast volume hr (X i)
  have hm := Real.exp_le_exp.mpr (show a*coverSize (box r) (X i) +
      (X i).card * siteReserve 4 r ≤
      1/4*coverSize (box r) (X i)+(a+1)*coverSize (box r) (X i) by
        linarith [Nat.cast_nonneg (α := ℝ) (coverSize (box r) (X i))])
  rw [Real.exp_add,Real.exp_add] at hm
  unfold v weight
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_right hm (mul_nonneg (by norm_num : (0:ℝ) ≤ 20) (hc i))


/-- Use one nonnegative price per label for regular tests, the
normalization, generated tensors and signed corrections. The
hypothesis on tests has the independent choices of the block integral.
A term that wraps can use the scalar subtraction alone. -/
theorem extract (hr : 0 < r) (ha : 0 ≤ a) (hR : 0 ≤ R) (hsmall : R ≤ 1/10)
    (ht : 0 < t) (ht' : t ≤ 1) (hx : ∀ i, root i ∈ X i)
    (P : I → Patch α) (take : I → Bool) (G : I → Config α → ℝ)
    (D D' A : I → Set (Config α)) (h1 : ∀ i, 1 ∈ D i)
    (hd : ∀ i, D' i ⊆ D i) (hA : ∀ i, D' i ⊆ A i) (hg : ∀ i U, U ∈ A i → Good (P i) t U)
    (hs : ∀ i (T : Trial α), T.admissible (P i) t (D' i) → ContDiff ℝ 5 (G i ∘ T.chart))
    (test : ∀ z J, (∀ i ∈ J, root i = z) → ∀ T : I → Trial α,
      (∀ i ∈ J, (T i).admissible (P i) t (D i)) →
      ∑ i ∈ J, weight r (a+2) (X i) * (T i).cost (G i) ≤ R) :
    let Y := enlarge root X
    ∃ c : I → ℝ,
      (∀ i, 0 ≤ c i ∧ ‖G i 1‖ ≤ c i ∧ ‖coefficient (P i) t (take i) (G i)‖ ≤ 16*c i/t^2 ∧
        Budget (P i) t (D' i) (rest (P i) t (take i) (G i)) (costFactor*c i)) ∧
      (∀ i U,
        let z := correction (P i) t (take i) (G i) (D i) (D' i) (A i) U
        |z| ≤ 1 ∧ |Real.exp z - 1| ≤ 20*c i) ∧
      (∀ z J, (∀ i ∈ J, root i = z) →
        ∑ i ∈ J, weight r (a+2) (Y i) * c i ≤ Real.exp (a+2) * R) ∧
      ∀ L y, ∑ i ∈ L with y ∈ Y i,
        weight r a (Y i) * (20*c i) * Real.exp ((Y i).card * siteReserve 4 r) ≤
          hitFactor r * (Real.exp (a+2) * R) := by
  intro Y
  obtain ⟨c,hc,hb,hw⟩ := envelopes P G D h1 ht root
    (fun i => weight r (a+2) (X i)) (fun _ => Real.exp_pos _) test
  have hh := more root X hr (by positivity : 0 ≤ a+2) hx c hc hw
  refine ⟨c,fun i => ⟨hc i,(hb i).value (h1 i),(hb i).coefficient_bound ht (h1 i) (take i),
    (hb i).remainder ht ht' (h1 i) (take i) (hd i) (fun U hu => hg i U (hA i hu)) (hs i)⟩,
    ?_,hh,hit root Y hr (by positivity) (fun i => mem_union_left _ (hx i)) c hc hh⟩
  intro i U z
  have hf : weight r (a+2) (X i) * c i ≤ R := by
    simpa using hw (root i) {i} (by simp)
  have he : c i ≤ R :=
    (le_mul_of_one_le_left (hc i) (Real.one_le_exp (by positivity))).trans hf
  have hz : |z| ≤ 10*c i := (hb i).correction_bound ht (h1 i) _ _ _ (hg i) U
  have hz' : |z| ≤ 1 := by linarith
  exact ⟨hz',(Real.abs_exp_sub_one_le hz').trans (by linarith)⟩

end Price


open RegularBlockEstimate (marked_threshold gain eventually_gain changeCost)
open Filter

def overhead (a : ℝ) := costFactor * Real.exp (a+2)

theorem one_le_overhead {a : ℝ} (ha : 0 ≤ a) : 1 ≤ overhead a :=
  one_le_mul_of_one_le_of_one_le (by norm_num [costFactor]) (Real.one_le_exp (by positivity))

/-- The extra cost of extraction and the added stencil can be paid
by the linear gain before fixing the periods, read radii or the price
K in the product estimates. The displayed multiplier is that of
the marked log ratio, before the final scalar and tensor subtraction. -/
theorem after_extraction (D : ℝ) (p : ℕ) {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    ∀ᶠ b : ℕ in atTop, D ≤ b ∧ 8*(a+5)*16^j ≤ b ∧
      ∀ (r : ℕ) (K : ℝ), 0 ≤ K →
      let θ := siteReserve 4 r / (6 + 48*changeCost r*(overhead a*K))
      0 < θ ∧ ∀ δ R : ℝ, 0 ≤ δ → δ ≤ θ → 0 ≤ R → R ≤ 1/5 →
        let L := (gain D p (a+2) j b + 12 * changeCost r * δ * K / siteReserve 4 r) * R
        6*δ ≤ siteReserve 4 r ∧ L ≤ 1/10 ∧ costFactor * (Real.exp (a+2)*L) ≤ R/2 := by
  have he := one_le_overhead ha
  have he' : 0 < overhead a := zero_lt_one.trans_le he
  filter_upwards [eventually_gain D p (a+2) j (by positivity : 0 < 1 / 4 / overhead a),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8*(a+5)*16^j))] with b hb hb'
  refine ⟨hb.1,hb',fun r K hK => ?_⟩
  intro θ
  have hσ := siteReserve_pos 4 r
  have hC := RegularBlockEstimate.changeCost_pos r
  refine ⟨by unfold θ; positivity,fun δ R hδ ht hR hR' => ?_⟩
  intro L
  obtain ⟨hs,hb''⟩ := marked_threshold ((le_div_iff₀' he').mp hb.2.2.le)
    (mul_nonneg he'.le hK) hδ ht
  have hh : overhead a * L ≤ R/2 := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hb'' hR).trans_eq
      (show 1/2*R=R/2 by ring))
    unfold L; ring
  refine ⟨hs,?_,by rw [← mul_assoc]; exact hh⟩
  by_cases hn : 0 ≤ L
  · exact (le_mul_of_one_le_left hn he).trans (hh.trans (by linarith))
  · linarith

end Mettapedia.QuantumTheory.YangMills.WilsonGuardedExtraction
