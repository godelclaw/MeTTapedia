import Mettapedia.ProbabilityTheory.BoundaryPropagation

/-!
# Affine bounds for continuation tests

A record with boundary weight σ is charged x + y σ. The two coefficients
are chosen jointly over the full family of tests before the exterior
integration. Feasibility at a given price can be checked on pairs, even
for an infinite family with no topology. This permits a separate exterior
history for each continuation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace Mettapedia.ProbabilityTheory.BoundaryContinuation

variable {I : Type*} {J M : ℝ} {σ f : I → ℝ}

/-- The budget M buys an affine upper bound with nonnegative coefficients. -/
def Fits (J : ℝ) (σ f : I → ℝ) (M : ℝ) : Prop :=
  ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ J*x + y ≤ M ∧ ∀ i, f i ≤ x + y*σ i

/-- Two readings share the available constant and boundary budgets. -/
def Pairs (J : ℝ) (σ f : I → ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ i j (a b : ℝ), 0 ≤ a → 0 ≤ b → a+b ≤ J →
    a*σ i+b*σ j ≤ 1 → a*f i + b*f j ≤ M

theorem Fits.pairs (hj : 0 ≤ J) (h : Fits J σ f M) : Pairs J σ f M := by
  obtain ⟨x,y,hx,hy,hm,hf⟩ := h
  refine ⟨le_trans (by positivity) hm, ?_⟩
  intro i j a b ha hb hJ hσ
  calc
    _ ≤ a*(x+y*σ i)+b*(x+y*σ j) := by gcongr <;> apply hf
    _ = (a+b)*x + (a*σ i+b*σ j)*y := by ring
    _ ≤ J*x + 1*y := by gcongr
    _ ≤ M := by simpa using hm

theorem Pairs.fits (hj : 0 < J) (h : Pairs J σ f M) : Fits J σ f M := by
  let S : Set ℝ := insert 0 {u | ∃ i, 1 < J*σ i ∧ u = (J*f i-M)/(J*σ i-1)}
  have he : S.Nonempty := ⟨0,Set.mem_insert _ _⟩
  have hm : 0 ≤ M := h.1
  have hup : ∀ u ∈ S, u ≤ M := by
    rintro u (rfl | ⟨i,hi,rfl⟩)
    · exact hm
    have hs : 0 < σ i := pos_of_mul_pos_right (zero_lt_one.trans hi) hj.le
    have ha := h.2 i i (1/σ i) 0 (by positivity) le_rfl
      (by rw [add_zero, div_le_iff₀ hs]; exact hi.le)
      (by rw [zero_mul,add_zero,div_mul_cancel₀ _ hs.ne'])
    rw [zero_mul, add_zero, div_mul_eq_mul_div, one_mul, div_le_iff₀ hs] at ha
    rw [div_le_iff₀ (sub_pos.mpr hi)]
    linarith only [mul_le_mul_of_nonneg_left ha hj.le]
  have hb : BddAbove S := ⟨M,hup⟩
  let y := sSup S
  have hy : 0 ≤ y := le_csSup hb (Set.mem_insert _ _)
  have hy' : y ≤ M := csSup_le he hup
  refine ⟨(M-y)/J,y,div_nonneg (sub_nonneg.mpr hy') hj.le,hy,?_,?_⟩
  · rw [mul_div_cancel₀ _ hj.ne',sub_add_cancel]
  intro j
  have ht : J*f j ≤ M + y*(J*σ j-1) := by
    rcases lt_trichotomy (J*σ j) 1 with hj' | hj' | hj'
    · have hle : y ≤ (M-J*f j)/(1-J*σ j) := by
        apply csSup_le he
        rintro u (rfl | ⟨i,hi,rfl⟩)
        · apply div_nonneg _ (sub_nonneg.mpr hj'.le)
          have ha := h.2 j j J 0 hj.le le_rfl (by simp) (by simpa using hj'.le)
          simpa using sub_nonneg.mpr (show J*f j ≤ M by simpa using ha)
        have hd : 0 < J*σ i - J*σ j := sub_pos.mpr (hj'.trans hi)
        let a := J*(1-J*σ j)/(J*σ i-J*σ j)
        let b := J*(J*σ i-1)/(J*σ i-J*σ j)
        have ha : 0 ≤ a := div_nonneg (mul_nonneg hj.le (sub_nonneg.mpr hj'.le)) hd.le
        have hb' : 0 ≤ b := div_nonneg (mul_nonneg hj.le (sub_nonneg.mpr hi.le)) hd.le
        have ha' : a+b = J := by
          unfold a b
          rw [← add_div,div_eq_iff hd.ne']
          ring
        have hc : a*σ i+b*σ j = 1 := by
          unfold a b
          rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hd.ne']
          ring
        have hh := h.2 i j a b ha hb' ha'.le hc.le
        unfold a b at hh
        rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_iff₀ hd] at hh
        rw [div_le_div_iff₀ (sub_pos.mpr hi) (sub_pos.mpr hj')]
        linarith only [hh]
      rw [le_div_iff₀ (sub_pos.mpr hj')] at hle
      linarith
    · have ha := h.2 j j J 0 hj.le le_rfl (by simp) (by simpa using hj'.le)
      simpa [hj'] using ha
    · have hl : (J*f j-M)/(J*σ j-1) ≤ y :=
        le_csSup hb (Set.mem_insert_of_mem _ ⟨j,hj',rfl⟩)
      rw [div_le_iff₀ (sub_pos.mpr hj')] at hl
      linarith
  apply le_of_mul_le_mul_left _ hj
  rw [mul_add,mul_div_cancel₀ _ hj.ne']
  linarith only [ht]

theorem fits_iff_pairs (hj : 0 < J) : Fits J σ f M ↔ Pairs J σ f M :=
  ⟨Fits.pairs hj.le,Pairs.fits hj⟩

def price (J : ℝ) (σ f : I → ℝ) := sInf {m | Fits J σ f m}

theorem Fits.cost (hj : 0 < J) (h : Fits J σ f M) : price J σ f ≤ M :=
  csInf_le (show BddBelow {m | Fits J σ f m} from
    ⟨0,fun _ hh => (Fits.pairs hj.le hh).1⟩) h

/-- Only an upper bound on the readings is needed for attainment. -/
theorem attained (hj : 0 < J) (hf : ∃ C : ℝ, ∀ i, f i ≤ C) :
    Fits J σ f (price J σ f) := by
  obtain ⟨C,hC⟩ := hf
  have he : {m | Fits J σ f m}.Nonempty :=
    ⟨J*(max C 0)+0,max C 0,0,le_max_right _ _,le_rfl,le_rfl,
      fun i => by simpa using (hC i).trans (le_max_left C 0)⟩
  apply Pairs.fits hj
  refine ⟨le_csInf he (fun _ hm => (Fits.pairs hj.le hm).1),?_⟩
  intro i j a b ha hb hJ hσ
  exact le_csInf he fun _ hm => (Fits.pairs hj.le hm).2 i j a b ha hb hJ hσ

theorem upper (hj : 0 < J) (hM : 0 ≤ M) (h : ∀ i, f i ≤ M) :
    price J σ f ≤ J*M := by
  apply Fits.cost hj
  exact ⟨M,0,hM,le_rfl,by simp,fun i => by simpa using h i⟩

theorem lower (hj : 1 ≤ J) (hσ : ∀ i, σ i ≤ 1) (hf : ∃ C : ℝ, ∀ i, f i ≤ C) (i : I) :
    f i ≤ price J σ f := by
  have h := attained (σ := σ) (zero_lt_one.trans_le hj) hf
  simpa using (h.pairs (zero_le_one.trans hj)).2 i i 1 0 zero_le_one le_rfl
    (by simpa using hj) (by simpa using hσ i)

variable {I' : Type*} {σ' f' : I' → ℝ} {Q L : ℝ}

/-- The two inequalities for the exterior measure act on the two
coefficients. The norm on coefficients charges the boundary loss once. -/
theorem Fits.push {Z : I' → Type*} [∀ i, MeasurableSpace (Z i)]
    {B : ∀ i, Measure (Z i)} [∀ i, IsFiniteMeasure (B i)]
    {prev : ∀ i, Z i → I} (h : Fits J σ f M)
    (hj : 0 ≤ J) (hq : 0 ≤ Q) (hQ : 2*Q ≤ J) (hl : 1 ≤ L)
    (hi : ∀ i, Integrable (fun z => σ (prev i z)) (B i))
    (hb : ∀ i, (B i).real Set.univ ≤ 1/2+Q*σ' i)
    (hs : ∀ i, (∫ z, σ (prev i z) ∂B i) ≤ L*σ' i)
    (hn : ∀ i z, 0 ≤ f (prev i z))
    (hp : ∀ i, f' i ≤ ∫ z, f (prev i z) ∂B i) :
    Fits J σ' f' (L*M) := by
  obtain ⟨x,y,hx,hy,hm,hf⟩ := h
  have hL : 0 ≤ L := zero_le_one.trans hl
  refine ⟨x/2,Q*x+L*y,by positivity,by positivity,?_,?_⟩
  · have hh : J*x ≤ L*(J*x) := le_mul_of_one_le_left (by positivity) hl
    linarith only [hh,mul_le_mul_of_nonneg_right hQ hx,mul_le_mul_of_nonneg_left hm hL]
  intro i
  refine (hp i).trans ((integral_mono_of_nonneg (ae_of_all _ (hn i))
    ((integrable_const x).add ((hi i).const_mul y)) (ae_of_all _ fun z => hf (prev i z))).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const x) ((hi i).const_mul y),integral_const,
    smul_eq_mul,integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_right (hb i) hx,mul_le_mul_of_nonneg_left (hs i) hy]

open BoundaryPropagation

/-- A fixed future test is chosen at each terminal record. Its pullback
may depend on every exterior coordinate. It is tested against the same
two coefficients throughout the integration. -/
theorem continuation {X Y Ω E F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Ω] {ν : Measure Ω}
    {A : F → Type*} [∀ e, MeasurableSpace (A e)]
    {μ : E → Measure X} {μ' : F → Measure Y}
    {B : ∀ e, Measure (A e)} [∀ e, IsFiniteMeasure (B e)]
    {prev : ∀ e, A e → E} {P : ∀ e, A e → Draw X Y ν}
    {R' : F → Y → Y → Prop}
    (comp : ∀ e f, Test (R' e) f →
      (∫ y, f y ∂μ' e) ≤ ∫ z, ∫ x, (P e z).pull f x ∂μ (prev e z) ∂B e)
    {t : E → ℝ} {u : F → ℝ}
    (hj : 0 < J) (hq : 0 ≤ Q) (hQ : 2*Q ≤ J) (hl : 1 ≤ L)
    (hi : ∀ e, Integrable (fun z => t (prev e z)) (B e))
    (hb : ∀ e, (B e).real Set.univ ≤ 1/2+Q*u e)
    (hs : ∀ e, (∫ z, t (prev e z) ∂B e) ≤ L*u e)
    {a : I → E} {b : I' → F} {start : I → X → ℝ} {finish : I' → Y → ℝ}
    (hf : ∀ i, Test (R' (b i)) (finish i))
    (next : ∀ i, A (b i) → I)
    (ha : ∀ i z, a (next i z) = prev (b i) z)
    (hp : ∀ i z, start (next i z) = (P (b i) z).pull (finish i))
    (hm : ∃ C : ℝ, ∀ i, (∫ x, start i x ∂μ (a i)) ≤ C) :
    price J (u ∘ b) (fun i => ∫ y, finish i y ∂μ' (b i)) ≤
      L * price J (t ∘ a) (fun i => ∫ x, start i x ∂μ (a i)) := by
  apply Fits.cost hj
  have hh := attained (σ := t ∘ a) (f := fun i => ∫ x, start i x ∂μ (a i)) hj hm
  refine hh.push (Z := fun i => A (b i)) (B := fun i => B (b i)) (prev := next)
    hj.le hq hQ hl ?_ (fun i => hb _) ?_ ?_ ?_
  · intro i
    simpa only [Function.comp_apply,ha] using hi (b i)
  · intro i
    simpa only [Function.comp_apply,ha] using hs (b i)
  · intro i z
    rw [hp]
    exact integral_nonneg fun x => integral_nonneg fun w =>
      mul_nonneg ((P (b i) z).nonneg _) ((hf i).nonneg _)
  · intro i
    simpa only [ha,hp] using comp _ _ (hf i)

end Mettapedia.ProbabilityTheory.BoundaryContinuation
