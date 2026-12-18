import Mettapedia.QuantumTheory.YangMills.SU2WilsonForwardNoise
import Mettapedia.QuantumTheory.YangMills.WilsonCenteredPaths
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Survival of a localized defect under centered blocking

Use integer lifts of centered cells in an inverse patch. A box can merge
in at most four coordinates. Once it is sufficiently narrow, a central
digit merges all remaining splits. Away from the center, one update
controls the outward diameter and subsequent regular updates also control
edges shared by two affected sites.

The count below is conditional on explicit local diameter, shared-edge
and merger inequalities. It counts distinct possible initial sites,
even if the trajectories of the link fields have different errors.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.CenteredDefect
open CenteredConnectors

def digit (k : ℕ) (x : ℕ → Site) (i : ℕ) : Site :=
  fun j => x i j - (2*(k:ℤ)+1)*x (i+1) j

def Address (k : ℕ) (x : ℕ → Site) : Prop := ∀ i, digit k x i ∈ tile k

variable {k B N K : ℕ} {x y z : ℕ → Site}

private lemma Address.propagate (hx : Address k x) (hy : Address k y)
    (i : ℕ) (j : Axis) {r : ℤ} (h : x (i+1) j + r + 1 ≤ y (i+1) j) :
    x i j + (2*(k:ℤ)+1)*r + 1 ≤ y i j := by
  have ha := (mem_tile.mp (hx i) j).2
  have hb := (mem_tile.mp (hy i) j).1
  unfold digit at ha hb
  linarith [mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ 2*k+1 by omega)]

private lemma Address.order (hx : Address k x) (hy : Address k y) (j : Axis)
    (h : x 0 j ≤ y 0 j) (i : ℕ) : x i j ≤ y i j := by
  induction i with
  | zero => exact h
  | succ i ih =>
      by_contra hl
      have := hy.propagate hx i j (r := 0) (by omega)
      omega

private lemma Address.separate (hx : Address k x) (hy : Address k y)
    (i : ℕ) (j : Axis) {r : ℤ} (h : x i j + r + 1 ≤ y i j) :
    x 0 j + (2*(k:ℤ)+1)^i*r + 1 ≤ y 0 j := by
  induction i generalizing r with
  | zero => simpa
  | succ i ih =>
      rw [pow_succ, mul_assoc]
      exact ih (hx.propagate hy i j h)

def splits (x y : ℕ → Site) (i : ℕ) : Finset Axis :=
  univ.filter (fun j => x i j < y i j)

theorem split_bound (x y : ℕ → Site) (i : ℕ) : #(splits x y i) ≤ 4 :=
  (card_le_univ _).trans (by simp [Axis])

theorem split_drop (hx : Address k x) (hy : Address k y) (i : ℕ) :
    splits x y (i+1) ⊆ splits x y i := by
  intro j hj
  have he := (mem_filter.mp hj).2
  have := hx.propagate hy i j (r := 0) (by omega)
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

/-- After reduction of the box, a central digit at any site in it
places the entire next box at a single site. -/
theorem center_merges (hk : 1 ≤ k)
    (hx : Address k x) (hy : Address k y) (hz : Address k z)
    (hbox : ∀ j, x 0 j ≤ z 0 j ∧ z 0 j ≤ y 0 j ∧
      y 0 j - x 0 j < (2*(k:ℤ)+1)^B) {i : ℕ} (hi : B ≤ i)
    (hc : digit k z i = 0) : #(splits x y (i+1)) = 0 := by
  have hd : (2*(k:ℤ)+1)^B ≤ (2*(k:ℤ)+1)^i :=
    pow_le_pow_right₀ (by omega) hi
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro j hj
  have hj' := (mem_filter.mp hj).2
  obtain ⟨hu,hv,hw⟩ := hbox j
  have hxy : y i j ≤ x i j + 1 := by
    by_contra h
    have := hx.separate hy i j (r := 1) (by omega)
    omega
  have hxz := hx.order hz j hu i
  have hzy := hz.order hy j hv i
  have ha := (mem_tile.mp (hx i) j).2
  have hb := (mem_tile.mp (hy i) j).1
  have he : digit k z i j = 0 := congrFun hc j
  unfold digit at ha hb he
  rcases le_or_gt (z (i+1) j) (x (i+1) j) with hlo|hhi
  · have hh : z (i+1) j + 1 ≤ y (i+1) j := by omega
    linarith [mul_le_mul_of_nonneg_left hh (show (0:ℤ) ≤ 2*k+1 by omega)]
  · have hh : x (i+1) j + 1 ≤ z (i+1) j := by omega
    linarith [mul_le_mul_of_nonneg_left hh (show (0:ℤ) ≤ 2*k+1 by omega)]

/-- The shared-edge estimate may have a large coefficient C multiplying
the outward diameter. Discount shared edges only in the size function. -/
def size (C d h : ℝ) : ℝ := d + h / (64*C)

/-- Local estimates on a lifted box with lower and upper corners x and y
and one distinguished point z. Diameters are in chord units. -/
structure Evolution (k B N : ℕ) (x y z : ℕ → Site) (d h : ℕ → ℝ)
    (C A ε : ℝ) : Prop where
  side : 1 ≤ k
  lo : Address k x
  hi : Address k y
  addr : Address k z
  box : ∀ j, x 0 j ≤ z 0 j ∧ z 0 j ≤ y 0 j ∧
    y 0 j - x 0 j < (2*(k:ℤ)+1)^B
  coupling : 1 ≤ C
  loss : 2 ≤ A
  outward : ∀ i, 0 ≤ d i ∧ d i ≤ 2
  shared : ∀ i, 0 ≤ h i ∧ h i ≤ 2
  diameter : ∀ i, B ≤ i → i < N → #(splits x y (i+1)) = #(splits x y i) →
    (digit k z i ≠ 0 ∨ d i ≤ 11/10) → d (i+1) ≤ d i/2 + 6*ε
  edge : ∀ i, B ≤ i → i < N → #(splits x y (i+1)) = #(splits x y i) →
    h (i+1) ≤ h i/20 + C*(d i + ε)
  merger : ∀ i, B ≤ i → i < N → #(splits x y (i+1)) < #(splits x y i) →
    size C (d i) (h i) ≤ 11/10 →
    size C (d (i+1)) (h (i+1)) ≤ A/2 * size C (d i) (h i) + 7*ε

/-- At the final time a surviving defect must exceed δ A⁴.
The allowable error and the relaxation time use δ before merger losses. -/
structure Margin (A δ ε : ℝ) (K : ℕ) : Prop where
  pos : 0 < δ
  small : δ * A^4 ≤ 1
  nonneg : 0 ≤ ε
  error : ε ≤ δ/128
  window : (7/8:ℝ)^K*(11/10) ≤ δ

/-- The window and the admissible error can be fixed from the merger
factor and the final detection threshold alone. -/
theorem margins {A θ : ℝ} (ha : 2 ≤ A) (ht : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ * A^4 ≤ θ ∧ ∃ K : ℕ, ∀ ε : ℝ,
      0 ≤ ε → ε ≤ δ/128 → Margin A δ ε K := by
  let δ := min θ 1 / A^4
  have hp : 0 < A := by linarith
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * A^4 = min θ 1 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨K,hK⟩ := exists_pow_lt_of_lt_one (show 0 < δ * (10/11) by positivity)
    (by norm_num : (7:ℝ)/8 < 1)
  exact ⟨δ, hd, he.le.trans (min_le_left _ _), K, fun _ h h' =>
    ⟨hd, he.le.trans (min_le_right _ _), h, h', by linarith⟩⟩

namespace Evolution

variable {d h : ℕ → ℝ} {C A δ ε : ℝ}
    (e : Evolution k B N x y z d h C A ε) (m : Margin A δ ε K)

include e

theorem monotone_splits : Antitone (fun i => #(splits x y i)) :=
  antitone_nat_of_succ_le fun i => card_le_card (split_drop e.lo e.hi i)

private lemma outward_le (i : ℕ) : d i ≤ size C (d i) (h i) := by
  have hc := e.coupling
  have hh := (e.shared i).1
  exact le_add_of_nonneg_right (by positivity)

include m

private lemma threshold (i : ℕ) :
    δ ≤ δ * A^(4 - #(splits x y i)) ∧ δ * A^(4 - #(splits x y i)) ≤ δ*A^4 := by
  have ha : 1 ≤ A := by linarith [e.loss]
  exact ⟨le_mul_of_one_le_right m.pos.le (one_le_pow₀ ha),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (Nat.sub_le _ _)) m.pos.le⟩

private lemma regular {i : ℕ} (hi : B ≤ i) (hn : i < N)
    (he : #(splits x y (i+1)) = #(splits x y i)) (hs : size C (d i) (h i) ≤ 11/10) :
    size C (d (i+1)) (h (i+1)) ≤ 3/4 * size C (d i) (h i) + 7*ε := by
  have hc := e.coupling
  have hp : 0 < C := by linarith
  have hh := (e.shared i).1
  have h₁ := e.diameter i hi hn he (.inr ((e.outward_le i).trans hs))
  have h₂ : h (i+1) / (64*C) ≤ h i / (64*C) / 20 + (d i + ε)/64 := by
    refine (div_le_div_of_nonneg_right (e.edge i hi hn he) (by positivity : 0 ≤ 64*C)).trans ?_
    apply le_of_eq
    field_simp
  unfold size
  linarith [show 0 ≤ h i/(64*C) by positivity, (e.outward i).1, m.nonneg]

private lemma off {i : ℕ} (hi : B ≤ i) (hn : i < N)
    (he : #(splits x y (i+1)) = #(splits x y i)) (hz : digit k z i ≠ 0) :
    size C (d (i+1)) (h (i+1)) ≤ 11/10 := by
  have hc := e.coupling
  have hh : h (i+1)/(64*C) ≤ 1/32 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(e.shared (i+1)).2]
  have hδ := (e.threshold m i).1.trans ((e.threshold m i).2.trans m.small)
  unfold size
  linarith [e.diameter i hi hn he (.inl hz), (e.outward i).2, m.error]

private lemma propagate {i : ℕ} (hi : B ≤ i) (hn : i < N)
    (hs : size C (d i) (h i) ≤ δ * A^(4 - #(splits x y i))) :
    size C (d (i+1)) (h (i+1)) ≤ δ * A^(4 - #(splits x y (i+1))) := by
  have ht := (e.threshold m i).1
  have ha := e.loss
  have hu : size C (d i) (h i) ≤ 11/10 := by
    linarith [(e.threshold m i).2, m.small]
  rcases eq_or_lt_of_le (card_le_card (split_drop e.lo e.hi i)) with he|hl
  · rw [he]
    linarith [e.regular m hi hn he hu, m.error, m.pos]
  · have hh : δ * A^(4 - #(splits x y i)) * A ≤ δ * A^(4 - #(splits x y (i+1))) := by
      rw [mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ A)
        (by have := split_bound x y i; omega)) m.pos.le
    refine (e.merger i hi hn hl hu).trans (le_trans ?_ hh)
    linarith [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ A),
      le_mul_of_one_le_right (m.pos.le.trans ht) (by linarith : 1 ≤ A), m.error, m.pos]

variable (survives : δ*A^4 < size C (d N) (h N))

include survives

private lemma floor {i : ℕ} (hi : B ≤ i) (hn : i ≤ N) : δ < size C (d i) (h i) := by
  by_contra! hu0
  have hr (j : ℕ) (hl : i ≤ j) (hj : j ≤ N) :
      size C (d j) (h j) ≤ δ * A^(4 - #(splits x y j)) := by
    induction j, hl using Nat.le_induction with
    | base => exact hu0.trans (e.threshold m i).1
    | succ j hij ih => exact e.propagate m (hi.trans hij) hj (ih (by omega))
  exact survives.not_ge ((hr N hn le_rfl).trans (e.threshold m N).2)

private lemma central {i : ℕ} (hi : B ≤ i) (hn : i+(K+1) ≤ N)
    (he : #(splits x y (i+(K+1))) = #(splits x y i)) : digit k z i = 0 := by
  have hm := e.monotone_splits
  have ht (j : ℕ) (hj : i ≤ j) (hu : j ≤ i+K) :
      #(splits x y (j+1)) = #(splits x y j) := by
    exact le_antisymm (hm (show j ≤ j+1 by omega))
      ((hm hj).trans (he.ge.trans (hm (show j+1 ≤ i+(K+1) by omega))))
  by_contra hz
  have hstep (l : ℕ) (hl : l ≤ K) :
      size C (d (i+1+l)) (h (i+1+l)) ≤ (7/8:ℝ)^l*(11/10) := by
    induction l with
    | zero =>
        rw [pow_zero, one_mul]
        exact e.off m hi (by omega) (ht i le_rfl (by omega)) hz
    | succ l ih =>
        have hb := ih (by omega)
        have hu : (7/8:ℝ)^l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hs := e.regular m (show B ≤ i+1+l by omega) (by omega)
          (ht _ (by omega) (by omega)) (by linarith)
        have hf := e.floor m survives (show B ≤ i+1+l by omega) (by omega)
        rw [pow_succ]
        change size C (d (i+1+l+1)) (h (i+1+l+1)) ≤ _
        linarith [m.error, m.pos]
  exact (e.floor m survives (show B ≤ i+1+K by omega) (by omega)).not_ge
    ((hstep K le_rfl).trans m.window)

private lemma decline (l : ℕ) (hl : B+l*(K+1) ≤ N) :
    #(splits x y (B+l*(K+1))) ≤ 4-l := by
  induction l with
  | zero => exact split_bound _ _ _
  | succ l ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc] at hl ⊢
      have hh := ih (by omega)
      set i := B + l*(K+1)
      have hi : B ≤ i := by unfold i; omega
      have hm := e.monotone_splits
      rcases eq_or_lt_of_le (hm (show i ≤ i+(K+1) by omega)) with he|hlt
      · have hc := center_merges e.side e.lo e.hi e.addr e.box hi
          (e.central m survives hi hl he)
        exact (hm (show i+1 ≤ i+(K+1) by omega)).trans (hc.le.trans (Nat.zero_le _))
      · change #(splits x y (i+(K+1))) < #(splits x y i) at hlt
        omega

/-- Only the first B+4(K+1) and the last K digits can vary in a surviving
history. The locations are restricted even when the mergers are unobserved. -/
theorem middle_zero {i : ℕ} (hi : B + 4*(K+1) ≤ i) (hn : i + (K+1) ≤ N) :
    digit k z i = 0 := by
  have he : #(splits x y i) ≤ 0 :=
    (e.monotone_splits hi).trans (e.decline m survives 4 (by omega))
  apply e.central m survives (by omega) hn
  exact le_antisymm (e.monotone_splits (by omega : i ≤ i+(K+1)))
    (he.trans (Nat.zero_le _))

end Evolution

def code (k B N K : ℕ) (z : ℕ → Site) :
    (Fin (B + 4*(K+1)) → Site) × (Fin K → Site) :=
  (fun j => digit k z j.val, fun j => digit k z (N-1-j.val))

private lemma decode (he : x N = y N) (hc : code k B N K x = code k B N K y)
    (hx : ∀ i, B + 4*(K+1) ≤ i → i + (K+1) ≤ N → digit k x i = 0)
    (hy : ∀ i, B + 4*(K+1) ≤ i → i + (K+1) ≤ N → digit k y i = 0) :
    x 0 = y 0 := by
  have hd (i : ℕ) (hi : i < N) : digit k x i = digit k y i := by
    rcases lt_or_ge i (B+4*(K+1)) with hl|hl
    · exact congrFun (congrArg Prod.fst hc) ⟨i,hl⟩
    rcases le_or_gt (i + (K+1)) N with hr|hr
    · rw [hx i hl hr, hy i hl hr]
    · have ht := congrFun (congrArg Prod.snd hc) ⟨N-1-i,by omega⟩
      change digit k x (N-1-(N-1-i)) = digit k y (N-1-(N-1-i)) at ht
      rwa [show N-1-(N-1-i) = i by omega] at ht
  have hu (j : ℕ) (hj : j ≤ N) : x j = y j := by
    induction hj using Nat.decreasingInduction with
    | self => exact he
    | of_succ j hj ih =>
        funext a
        have h := congrFun (hd j hj) a
        unfold digit at h
        rw [ih] at h
        omega
  exact hu 0 (Nat.zero_le _)

def allowance (k B K : ℕ) : ℕ := ((2*k+1)^4)^(B+4*(K+1)+K)

/-- Number of possible surviving sites in the inverse patch of a fixed
terminal site. Each can have its own box, local constants and errors. -/
theorem location_bound (k B N K : ℕ) (w : Site) (S : Finset Site)
    (hs : ∀ v ∈ S, ∃ (x y z : ℕ → Site) (d h : ℕ → ℝ) (C A δ ε : ℝ),
      Evolution k B N x y z d h C A ε ∧ Margin A δ ε K ∧
      δ*A^4 < size C (d N) (h N) ∧ z 0 = v ∧ z N = w) :
    #S ≤ allowance k B K := by
  choose! x y z d h C A δ ε he hm ht h0 hn using hs
  let U : Finset (Fin (B + 4*(K+1)) → Site) := Fintype.piFinset fun _ => tile k
  let V : Finset (Fin K → Site) := Fintype.piFinset fun _ => tile k
  have hu : #(U ×ˢ V) = allowance k B K := by
    simp [U, V, Fintype.card_piFinset, tile_card, allowance, pow_add, mul_assoc]
  rw [← hu]
  refine card_le_card_of_injOn (fun v => code k B N K (z v)) ?_ ?_
  · intro v hv
    have hh := (he v hv).addr
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun _ => hh _,
      Fintype.mem_piFinset.mpr fun _ => hh _⟩
  · intro v hv u hu hc
    rw [← h0 v hv, ← h0 u hu]
    exact decode ((hn v hv).trans (hn u hu).symm) hc
      (fun _ => (he v hv).middle_zero (hm v hv) (ht v hv))
      (fun _ => (he u hu).middle_zero (hm u hu) (ht u hu))

/-- The probability budget uses a common upper bound on the failure of
the local estimates. Only this error is multiplied by the number of
inverse sites, even when the bounds at the different sites refer to
different laws. -/
theorem summed_survival (k B N K : ℕ) (w : Site) (S : Finset Site)
    (p : Site → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (hp : ∀ v ∈ S, p v ≤ 1)
    (hs : ∀ v ∈ S, τ < p v →
      ∃ (x y z : ℕ → Site) (d h : ℕ → ℝ) (C A δ ε : ℝ),
      Evolution k B N x y z d h C A ε ∧ Margin A δ ε K ∧
      δ*A^4 < size C (d N) (h N) ∧ z 0 = v ∧ z N = w) :
    ∑ v ∈ S, p v ≤ (allowance k B K : ℝ) + #S * τ := by
  have hc := location_bound k B N K w (S.filter fun v => τ < p v)
    (fun v hv => hs v (mem_filter.mp hv).1 (mem_filter.mp hv).2)
  calc
    _ ≤ ∑ v ∈ S, ((if τ < p v then (1:ℝ) else 0) + τ) := by
      exact sum_le_sum fun v hv => by split <;> linarith [hp v hv]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
        mul_one]
      exact add_le_add_left (by exact_mod_cast hc) _

open MeasureTheory SU2WilsonForwardNoise SU2WilsonBlockPilot
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

/-- Sum of terminal event probabilities for the normalized SU(2) kernels.
A deterministic box estimate is required only on histories of small
discrepancy. The initial data and even the forward laws can vary from
one candidate ancestor to another. -/
theorem kernel_survival {ι : Type*} [Fintype ι] (k B N K : ℕ) (w : Site)
    (S : Finset Site) (D : Finset ι) (H : Site → History ι)
    (U : Site → Set (ι → SU2)) (hU : ∀ v ∈ S, MeasurableSet (U v))
    {β : ℝ} (hβ : 0 ≤ β) (t : ℝ)
    (hp : ∀ v ∈ S, ∀ i ∈ D, ∀ u, 2*β ≤ (H v).precision i u)
    (hh : ∀ v ∈ S, ∀ u ∈ U v,
      (∀ i ∈ D, square ((H v).mean i u) (u i) ≤ t^2) →
      ∃ (x y z : ℕ → Site) (d h : ℕ → ℝ) (C A δ ε : ℝ),
      Evolution k B N x y z d h C A ε ∧ Margin A δ ε K ∧
      δ*A^4 < size C (d N) (h N) ∧ z 0 = v ∧ z N = w) :
    (∑ v ∈ S, ∫ u in U v, (H v).density u ∂History.haar ι) ≤
      (allowance k B K : ℝ) + #S * (#D * Real.exp (3/2 * Real.log 2 - β*t^2/2)) := by
  apply summed_survival k B N K w S _ (by positivity)
  · intro v _
    refine le_trans ?_ (H v).normalized.le
    exact setIntegral_le_integral (integrable_continuous_fun _ (H v).density.continuous)
      (ae_of_all _ fun u => ((H v).density_pos u).le)
  intro v hv hu
  by_contra hf
  apply hu.not_ge
  exact (H v).discrepancy_tail D hβ t (hp v hv) (hU v hv)
    (fun u h hu' => hf (hh v hv u h hu'))

open Mettapedia.ProbabilityTheory.BoundaryPropagation

/-- After any number of steps of the boundary comparison, sum first
over all labels of one ancestor. A common allowance on the individual
site sums pays for every possible surviving location. Individual labels
can use different terminal boundary data and tests. -/
theorem sum_after_transport {I E X : Type*} [MeasurableSpace X] (k B N K : ℕ)
    (w : Site) (S : Finset Site) (T : Site → Finset I)
    (μ : Site → I → E → Measure X) [∀ v l e, IsFiniteMeasure (μ v l e)]
    (R : Site → I → E → X → X → Prop) (U : Site → I → E → Set X)
    (e : Site → I → E) (f : Site → I → X → ℝ)
    (m : Site → I → ℝ) {M p : ℝ} (hM : 0 ≤ M) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ v ∈ S, ∑ l ∈ T v, m v l ≤ M)
    (hb : ∀ v ∈ S, ∀ l ∈ T v, Bound (μ v l) (R v l) (U v l) (m v l) p)
    (ht : ∀ v ∈ S, ∀ l ∈ T v, Test (R v l (e v l)) (f v l))
    (hw : ∀ v ∈ S, ∀ l ∈ T v, ∀ u ∈ U v l (e v l), 0 < f v l u →
      ∃ (x y z : ℕ → Site) (d h : ℕ → ℝ) (C A δ ε : ℝ),
      Evolution k B N x y z d h C A ε ∧ Margin A δ ε K ∧
      δ*A^4 < size C (d N) (h N) ∧ z 0 = v ∧ z N = w) :
    (∑ v ∈ S, ∑ l ∈ T v, ∫ u, f v l u ∂μ v l (e v l)) ≤
      M * (p * allowance k B K + (1-p) * #S) := by
  let Q (v : Site) := ∃ l ∈ T v, ∃ u ∈ U v l (e v l), 0 < f v l u
  have hc : #(S.filter Q) ≤ allowance k B K := by
    refine location_bound k B N K w _ ?_
    intro v hv
    obtain ⟨h, l, hl, u, hu, hu'⟩ := mem_filter.mp hv
    exact hw v h l hl u hu hu'
  have hv (v : Site) (h : v ∈ S) :
      (∑ l ∈ T v, ∫ u, f v l u ∂μ v l (e v l)) ≤ M * ((if Q v then p else 0) + (1-p)) := by
    by_cases hq : Q v
    · simp [hq]
      refine le_trans (sum_le_sum (fun l hl => ?_)) (hm v h)
      simpa using hb v h l hl (e v l) _ (ht v h l hl) 0 ⟨le_rfl, zero_le_one⟩
        (fun u _ => by simpa using (ht v h l hl).le u)
    · rw [ite_eq_right hq, zero_add]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm v h) (sub_nonneg.mpr hp.2))
      rw [sum_mul]
      refine sum_le_sum (fun l hl => ?_)
      have hz (u : X) (hu : u ∈ U v l (e v l)) : f v l u ≤ 1-1 := by
        rw [sub_self]
        exact le_of_not_gt (fun he => hq ⟨l,hl,u,hu,he⟩)
      simpa using hb v h l hl (e v l) _ (ht v h l hl) 1 ⟨zero_le_one, le_rfl⟩ hz
  refine (sum_le_sum hv).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_comm _ p, mul_comm _ (1-p)]
  gcongr
  exact hp.1

/-- For any positive net discount, choose the window before bounding
the noise on its inverse patch. The product p of good step fractions
need only leave one additional site in the preceding estimate. -/
theorem window (k B K : ℕ) {C r q : ℝ} (hc : 0 < C) (hr : 0 ≤ r)
    (hq : r < q) (hu : q < 1) :
    ∃ H : ℕ, 0 < H ∧ q^H < 1/4 ∧
      ∀ (S : Finset Site) (p : ℝ), p ≤ 1 → (1-p)*#S ≤ 1 →
        C * r^H * (p * allowance k B K + (1-p) * #S) ≤ q^H := by
  let L : ℝ := allowance k B K
  have hl : 0 ≤ L := by unfold L; positivity
  have hp := hr.trans_lt hq
  have hdiv : r/q < 1 := (div_lt_one hp).mpr hq
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (show 0 < 1/(C*(L+1)) by positivity) hdiv
  obtain ⟨l,hlt⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/4) hu
  let H := j+l+1
  have hleft := pow_le_pow_of_le_one (by positivity : 0 ≤ r/q) hdiv.le
    (show j ≤ H by unfold H; omega)
  have hright := pow_le_pow_of_le_one hp.le hu.le (show l ≤ H by unfold H; omega)
  refine ⟨H, by unfold H; omega, hright.trans_lt hlt, ?_⟩
  intro S p hpu hS
  have he := (lt_div_iff₀ (by positivity : 0 < C*(L+1))).mp (hleft.trans_lt hj)
  rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at he
  refine le_trans (b := C * r^H * (L+1)) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (mul_le_of_le_one_left hl hpu) hS
  · linarith

end Mettapedia.QuantumTheory.YangMills.CenteredDefect
