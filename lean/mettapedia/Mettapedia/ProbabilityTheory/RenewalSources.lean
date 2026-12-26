import Mettapedia.ProbabilityTheory.SparseExponentialSources

/-!
# Exponential tests with a decreasing time scale

A measurement at time t may use earlier resources while every intervening
clock still reaches t. Test the load in the window from i to i + B i,
stopping when the clock drops below half its initial value. Within such
a window give exclusion to intersecting neighborhoods. At any resource
the remaining requests decrease geometrically, even for an arbitrarily
fast drop of the clock. This gives a factor of two independent of depth.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace Mettapedia.ProbabilityTheory.RenewalSources

open FiniteExponentialSources

variable {ι Z : Type*} (B : ℕ → ℝ) (t : ι → ℕ) (A : ι → Set Z)

/-- A single forward window. -/
def Window (i j : ℕ) : Prop :=
  i ≤ j ∧ (j : ℝ) ≤ i + B i ∧ B i ≤ 2 * B j

/-- Truncate the backward interval just after the last clock that fails. -/
def Reaches (i j : ℕ) : Prop :=
  i ≤ j ∧ ∀ h, i ≤ h → h ≤ j → (j : ℝ) ≤ h + B h

def Conflict (r s : ι) : Prop :=
  (A r ∩ A s).Nonempty ∧ (Window B (t r) (t s) ∨ Window B (t s) (t r))

variable {B t A} {S : Finset ι} {w : ι → ℝ}

theorem conflict_symm (r s : ι) (h : Conflict B t A r s) : Conflict B t A s r :=
  ⟨by rw [Set.inter_comm]; exact h.1, h.2.symm⟩

/-- At the earliest remaining record, all still competing records are
visible in one forward window. The loss of a factor two occurs later,
in the backward estimate. -/
theorem removable (hB : ∀ i, 0 ≤ B i)
    (hw : ∀ r ∈ S, 0 ≤ w r) (hne : ∀ r ∈ S, (A r).Nonempty)
    (hl : ∀ r ∈ S, ∑ s ∈ S.filter (fun s =>
      (A r ∩ A s).Nonempty ∧ Window B (t r) (t s)), w s ≤ 1) :
    Removable S (Conflict B t A) w := by
  intro T hT hn
  obtain ⟨r, hr, hmin⟩ := T.exists_min_image t hn
  let U := (T.erase r).filter (Conflict B t A r)
  have he : insert r U ⊆ S.filter (fun s =>
      (A r ∩ A s).Nonempty ∧ Window B (t r) (t s)) := by
    intro s hs
    rcases mem_insert.mp hs with h|h
    · subst s
      refine mem_filter.mpr ⟨hT hr, by simpa using hne r (hT hr), le_rfl, ?_, ?_⟩
      · exact le_add_of_nonneg_right (hB _)
      · linarith [hB (t r)]
    obtain ⟨hg,ho,hw'⟩ := mem_filter.mp h
    have hs' := (mem_erase.mp hg).2
    refine mem_filter.mpr ⟨hT hs', ho, ?_⟩
    rcases hw' with h|h
    · exact h
    · have hh := le_antisymm (hmin s hs') h.1
      rw [hh] at h ⊢
      exact h
  refine ⟨r, hr, ?_⟩
  have hn' : r ∉ U := fun h => notMem_erase r T (mem_filter.mp h).1
  change w r + ∑ s ∈ U, w s ≤ 1
  rw [← sum_insert hn']
  exact (sum_le_sum_of_subset_of_nonneg he (fun j hj _ => hw j (mem_filter.mp hj).1)).trans
    (hl r (hT hr))

/-- Total demand at a common resource in any compatible sublist. -/
theorem incoming (hB : ∀ i, 0 ≤ B i) (hd : Antitone B)
    (hp : (S : Set ι).Pairwise (fun r s => ¬ Conflict B t A r s))
    {i : ℕ} {z : Z} (hu : ∀ r ∈ S, z ∈ A r ∧ Reaches B i (t r)) :
    ∑ r ∈ S, B (t r) ≤ 2 * B i := by
  suffices hh : ∀ d : ℝ, 0 ≤ d → (∀ r ∈ S, B (t r) ≤ d) →
      ∑ r ∈ S, B (t r) ≤ 2 * d from
    hh _ (hB i) (fun r hr => hd (hu r hr).2.1)
  clear hd
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro d hd hbd
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty]; positivity
    obtain ⟨r, hr, hm⟩ := S.exists_min_image t h
    obtain ⟨hz,hi,_⟩ := hu r hr
    have ht := ih (S.erase r) (erase_ssubset hr)
      (hp.mono (by simpa only [coe_subset] using erase_subset r S))
      (fun s hs => hu s (mem_erase.mp hs).2) (B (t r)/2) (by have := hB (t r); positivity)
    have hhalf (s : ι) (hs : s ∈ S.erase r) : B (t s) ≤ B (t r)/2 := by
      obtain ⟨hne,hs'⟩ := mem_erase.mp hs
      obtain ⟨hz',_,hj⟩ := hu s hs'
      have hle := hm s hs'
      by_contra! hgt
      exact hp hr hs' hne.symm ⟨⟨z,hz,hz'⟩, Or.inl ⟨hle, hj _ hi hle, by linarith⟩⟩
    rw [← add_sum_erase _ _ hr]
    linarith [ht hhalf, hbd r hr]

variable {E : Type*} {u : E → ℕ} {x : E → Z} {Y : ι → Finset E}

theorem first_reach (hB : ∀ i, 0 ≤ B i) (j : ℕ) :
    ∃ i, Reaches B i j ∧ (i = 0 ∨ (i-1:ℕ) + B (i-1) < (j : ℝ)) := by
  have he : ∃ i, Reaches B i j := by
    refine ⟨j, le_rfl, ?_⟩
    intro h h₁ h₂
    rw [le_antisymm h₁ h₂]
    exact le_add_of_nonneg_right (hB _)
  let i := Nat.find he
  have hi : Reaches B i j := Nat.find_spec he
  refine ⟨i, hi, or_iff_not_imp_left.mpr ?_⟩
  intro hn
  by_contra! h
  refine Nat.find_min he (show i-1 < i by omega) ⟨le_trans (Nat.sub_le ..) hi.1, ?_⟩
  intro k hk hk'
  by_cases hki : i ≤ k
  · exact hi.2 k hki hk'
  · rwa [show k = i-1 by omega]

/-- A nonempty path back to a failed clock pays the cap using only
the number of resources visited. There is no lower bound on the ratio
of adjacent clocks. -/
theorem long_path (hB : ∀ i, 0 < B i) (hd : Antitone B)
    {i j : ℕ} {T : Finset E} (h : (i-1:ℕ) + B (i-1) < (j : ℝ))
    (hlo : ∀ e ∈ T, i ≤ u e) (hpath : Icc i j ⊆ T.image u)
    {c : ℝ} (hc : 0 ≤ c) :
    c ≤ ∑ e ∈ T, c / B (u e) := by
  have hl := hB (i-1)
  have hn : B (i-1) ≤ (#T : ℝ) := by
    have hm : #(Icc i j) ≤ #T := (card_le_card hpath).trans card_image_le
    rw [Nat.card_Icc] at hm
    have hk : (j : ℝ) ≤ (i-1:ℕ) + (#T : ℝ) := by exact_mod_cast (show j ≤ i-1+#T by omega)
    linarith
  calc
    c ≤ ∑ _e ∈ T, c / B (i-1) := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ hl,mul_comm]
      exact mul_le_mul_of_nonneg_right hn hc
    _ ≤ _ := sum_le_sum fun e he =>
      div_le_div_of_nonneg_left hc (hB _) (hd ((Nat.sub_le _ _).trans (hlo e he)))

/-- Each observation either uses a sum of local charges or a whole
path from a failed clock. The latter case uses only its pointwise cap.
The price per resource is twice its weighted charge plus twice the cap. -/
theorem budget (hB : ∀ i, 0 < B i) (hd : Antitone B)
    (hload : ∀ (i : ℕ) (z : Z),
      ∑ r ∈ S.filter (fun r => z ∈ A r ∧ Reaches B i (t r)), B (t r) ≤ 2 * B i)
    {P : Finset E} {p : E → ℝ} {c : ℝ} {f : ι → ℝ}
    (hc : 0 ≤ c) (hn : ∀ e ∈ P, 0 ≤ p e)
    (hy : ∀ r ∈ S, Y r ⊆ P)
    (hu : ∀ r ∈ S, ∀ e ∈ Y r, x e ∈ A r ∧ Reaches B (u e) (t r))
    (hf : ∀ r ∈ S, f r ≤ c)
    (ha : ∀ r ∈ S, f r ≤ ∑ e ∈ Y r, p e ∨
      ∃ i : ℕ, (i-1:ℕ) + B (i-1) < (t r : ℝ) ∧
        (∀ e ∈ Y r, i ≤ u e) ∧ Icc i (t r) ⊆ (Y r).image u) :
    ∑ r ∈ S, B (t r) * f r ≤ 2 * ∑ e ∈ P, (B (u e) * p e + c) := by
  let g (e : E) := p e + c / B (u e)
  have he (r : ι) (hr : r ∈ S) : f r ≤ ∑ e ∈ Y r, g e := by
    unfold g
    rw [sum_add_distrib]
    rcases ha r hr with h|⟨i,h,he,ht⟩
    · exact le_add_of_le_of_nonneg h (sum_nonneg fun e _ => div_nonneg hc (hB _).le)
    · exact le_add_of_nonneg_of_le (sum_nonneg fun e he => hn e (hy r hr he))
        ((hf r hr).trans (long_path hB hd h he ht hc))
  calc
    _ ≤ ∑ r ∈ S, ∑ e ∈ P, if e ∈ Y r then B (t r) * g e else 0 := by
      refine sum_le_sum fun r hr => ?_
      rw [← sum_filter, show P.filter (· ∈ Y r) = Y r from filter_mem_eq_inter.trans
          (inter_eq_right.mpr (hy r hr)), ← mul_sum]
      exact mul_le_mul_of_nonneg_left (he r hr) (hB _).le
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun e he => ?_
      rw [← sum_filter,← sum_mul]
      let T := S.filter (fun r => e ∈ Y r)
      have ht : T ⊆ S.filter (fun r => x e ∈ A r ∧ Reaches B (u e) (t r)) := by
        intro r hr
        obtain ⟨hm,hv⟩ := mem_filter.mp hr
        exact mem_filter.mpr ⟨hm,hu r hm e hv⟩
      have hi := (sum_le_sum_of_subset_of_nonneg (f := fun r => B (t r)) ht
        (fun _ _ _ => (hB _).le)).trans (hload (u e) (x e))
      refine (mul_le_mul_of_nonneg_right hi
        (show 0 ≤ g e from add_nonneg (hn e he) (div_nonneg hc (hB _).le))).trans_eq ?_
      rw [mul_assoc, show B (u e) * g e = B (u e) * p e + c by
        unfold g
        rw [mul_add, mul_div_cancel₀ _ (hB _).ne']]

/-- A bound for the unweighted lists whose backward demand is at most
two suffices for arbitrary weights of forward load at most one.
The function f can include the subtraction of a log price per record. -/
theorem source {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hB : ∀ i, 0 ≤ B i) (hd : Antitone B)
    (hw : ∀ r ∈ S, 0 ≤ w r) (hne : ∀ r ∈ S, (A r).Nonempty)
    (hl : ∀ r ∈ S, ∑ s ∈ S.filter (fun s =>
      (A r ∩ A s).Nonempty ∧ Window B (t r) (t s)), w s ≤ 1)
    (f : ι → Ω → ℝ) (hf : ∀ r, Continuous (f r))
    (htest : ∀ T ⊆ S, (∀ (i : ℕ) (z : Z),
      ∑ r ∈ T.filter (fun r => z ∈ A r ∧ Reaches B i (t r)), B (t r) ≤ 2 * B i) →
      (∫ y, Real.exp (∑ r ∈ T, f r y) ∂μ) ≤ 1) :
    (∫ y, Real.exp (∑ r ∈ S, w r * f r y) ∂μ) ≤ 1 := by
  refine sparse_source μ (removable hB hw hne hl) conflict_symm hw f hf ?_
  intro T ht hp
  refine htest T ht fun i z =>
    incoming hB hd (hp.mono ?_) (z := z) (fun r hr => (mem_filter.mp hr).2)
  exact coe_subset.mpr (filter_subset ..)

end Mettapedia.ProbabilityTheory.RenewalSources
