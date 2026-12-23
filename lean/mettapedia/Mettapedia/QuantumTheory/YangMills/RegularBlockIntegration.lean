import Mettapedia.QuantumTheory.YangMills.RegularBlockEstimate
import Mettapedia.Combinatorics.PolymerGas.CoverAnchor
import Mettapedia.Combinatorics.PolymerGas.CoverMarked

/-!
# Regular block integration with a change of spatial anchor

For an incoming family of local log weights this gives the exact
mean and nonlinear decomposition, and a linear plus quadratic
estimate in the outgoing spatial norm. Different terms may be
evaluated at different fields and in different local coordinates.

This concerns product noise on a regular domain. It takes the chart
estimates as hypotheses. Exceptional events and the restoration of
affine cancellation after extraction require separate estimates.

The marked version compares with the integral obtained by deleting
only the incoming remainder. The other log weights need not enjoy any
affine cancellation.
-/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Topology Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.RegularBlockEstimate

open Mettapedia.Analysis Mettapedia.Combinatorics.PolymerGas CoverBox

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C D R a : ℝ} {k d b r t j u p : ℕ} {x : E}

/-- A distance weight squared per direction on the full output support. -/
def radius (t d : ℕ) : ℝ := ((1 + 2*(t:ℝ)*d)^2)⁻¹

theorem radius_pos (t d : ℕ) : 0 < radius t d := by unfold radius; positivity

/-- Only the differentiated slots incur the loss for changing anchors. -/
def changeCost (t : ℕ) : ℝ := 120 * ((1+2*(t:ℝ))^10 * (Nat.factorial 10 * Real.exp 1))

theorem changeCost_pos (t : ℕ) : 0 < changeCost t := by unfold changeCost; positivity

theorem change_anchor {f : E → ℝ} (hk : k ≤ 5) (hc : 0 ≤ C)
    (h : taylorSize 5 (radius t d) f x ≤ C) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ changeCost t * Real.exp d * C := by
  let L : ℝ := 1+2*(t:ℝ)*d
  have hl : 1 ≤ L := by unfold L; exact le_add_of_nonneg_right (by positivity)
  have hl' : 0 < L := zero_lt_one.trans_le hl
  have he : L^(2*k) ≤ (1+2*(t:ℝ))^10 * (Nat.factorial 10 * Real.exp 1) * Real.exp d := by
    calc
      _ ≤ ((1+2*(t:ℝ))*(1+d))^10 := by
        apply le_trans (pow_le_pow_right₀ hl (show 2*k ≤ 10 by omega))
        exact pow_le_pow_left₀ hl'.le (by unfold L; nlinarith [Nat.cast_nonneg (α := ℝ) t]) _
      _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_assoc, ← Real.exp_add]
        exact (div_le_iff₀' (by positivity)).mp
          (Real.pow_div_factorial_le_exp _ (by positivity) 10)
  have ht := (term_le_taylorSize (radius_pos t d).le hk f x).trans h
  rw [radius, inv_pow, ← pow_mul, div_eq_mul_inv, ← mul_inv, inv_mul_le_iff₀ (by positivity)] at ht
  have hn : (k.factorial:ℝ) ≤ 120 := by
    exact_mod_cast (Nat.factorial_le hk : k.factorial ≤ (5:ℕ).factorial)
  rw [changeCost, mul_assoc (120:ℝ) _ (Real.exp _)]
  exact ht.trans (mul_le_mul_of_nonneg_right
    ((mul_comm _ _).le.trans (mul_le_mul hn he (by positivity) (by norm_num))) hc)

/-- A sufficient test for the Taylor bound on each participating
integrand. The extra inverse radius in the derivatives of the chart
allows for the shift of the anchor to another point of the output. -/
theorem PointJet.taylor {f : F → ℝ} {g : E → F} {L : ℝ} (hl : 1 ≤ L)
    (hc : 0 ≤ C) (hr : 0 < R) (h : PointJet f g x C (L/R)) :
    taylorSize 5 R (f ∘ g) x ≤ 6 * C * L^5 := by
  obtain ⟨hf,hg,hf',hg'⟩ := h
  have hp := zero_lt_one.trans_le hl
  apply le_trans (b := ∑ _k ∈ range (5+1), C * L^5)
  · unfold taylorSize taylorCost
    apply sum_le_sum
    intro k hk
    have hk' : k ≤ 5 := Nat.le_of_lt_succ (mem_range.mp hk)
    calc
      _ ≤ R^k / k.factorial * (k.factorial * C * (L/R)^k) :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_comp_le hf hg
          (by exact_mod_cast hk') x (fun i hi => hf' i (hi.trans hk'))
          (fun i h1 hi => hg' i h1 (hi.trans hk'))) (by positivity)
      _ = C * L^k := by rw [div_pow]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hk') hc
  · simp [mul_assoc]

/-- Price for the nonlinear bound, with one additional unit of
the output exponent reserved for at most five derivatives. -/
def price (b r u j : ℕ) (a C : ℝ) : ℝ :=
  anchorCost 4 b r u j (a+1) C

def secondCost (t : ℕ) (K : ℝ) : ℝ :=
  3 * changeCost t * K^2 / siteReserve 4 t

variable {V H Θ Λ Ω : Type*} [Fintype V] [DecidableEq V]
    {n : Fin 4 → ℕ} [∀ i, NeZero (n i)] [NeZero b]

section

variable {X : Type*} (Y : V → Finset X)

abbrev clusters := connectedPlaquettes (Packet.reads Y)
abbrev footprint (S : Finset (Packet.Label Y)) := plaquetteSupport (Packet.reads Y) S

private theorem site_test [inst : DecidableEq X] (W : Finset X → ℝ)
    (hw : ∀ S, 1 ≤ W S) (hu : ∀ S T, ¬Disjoint S T → W (S ∪ T) ≤ W S * W T)
    {σ δ : ℝ} {m : V → ℝ} (hne : ∀ i, (Y i).Nonempty)
    (hs : 0 < σ) (hδ : 0 ≤ δ) (hsmall : 3 * δ ≤ σ) (hm : ∀ i, 0 ≤ m i)
    (hit : ∀ z, ∑ i : V with z ∈ Y i,
      W (Y i) * m i * Real.exp ((Y i).card * σ) ≤ δ) :
    KoteckyPreissCondition (plaquetteGraph (Packet.reads Y))
      (fun p => ((-Packet.budget Y m p : ℝ) : ℂ)) (Packet.total Y (Packet.allowance Y δ)) ∧
    (∀ S, 0 ≤ Packet.remainder Y m S) ∧
    ∀ z, ∑ S ∈ clusters Y with z ∈ footprint Y S,
      W (footprint Y S) * Packet.remainder Y m S ≤ 3 * δ / σ * δ := by
  have he : inst = Classical.typeDecidableEq X := Subsingleton.elim _ _
  subst inst
  refine Packet.nonlinear_hit Y W hw hu hne hs hδ hsmall hm ?_
  intro z
  simp only [mul_comm σ]
  apply le_trans _ (hit z)
  exact le_of_eq (sum_congr (by congr 1) (fun _ _ => rfl))

private theorem selected_test [inst : DecidableEq X] (W : Finset X → ℝ)
    (hw : ∀ S, 1 ≤ W S) (hu : ∀ S T, ¬Disjoint S T → W (S ∪ T) ≤ W S * W T)
    (M : Finset V) {σ δ ε : ℝ} {m : V → ℝ} (hne : ∀ i, (Y i).Nonempty)
    (hs : 0 < σ) (he : 0 ≤ ε) (hd : ε ≤ δ) (hsmall : 6 * δ ≤ σ) (hm : ∀ i, 0 ≤ m i)
    (hit : ∀ z, ∑ i : V with z ∈ Y i,
      W (Y i) * m i * Real.exp ((Y i).card * σ) ≤ δ)
    (hsel : ∀ z, ∑ i ∈ M with z ∈ Y i,
      W (Y i) * m i * Real.exp ((Y i).card * σ) ≤ ε) (z : X) :
    ∑ S ∈ clusters Y with z ∈ footprint Y S ∧ ¬Disjoint (Packet.factors Y S) M,
      W (footprint Y S) * Packet.remainder Y m S ≤ 12 * δ / σ * ε := by
  have hh : inst = Classical.typeDecidableEq X := Subsingleton.elim _ _
  subst inst
  refine Packet.marked_hit Y W hw hu M hne hs he hd hsmall hm ?_ ?_ z
  · intro y
    simp only [mul_comm σ]
    apply le_trans _ (hit y)
    exact le_of_eq (sum_congr (by congr 1) (fun _ _ => rfl))
  · intro y
    simp only [mul_comm σ]
    apply le_trans _ (hsel y)
    exact le_of_eq (sum_congr (by congr 1) (fun _ _ => rfl))

end

/-- The extra spatial allowance is on a connected output support. -/
theorem packets (o : Fine b n) (root : V → Fine b n) (X : V → Finset (Fine b n))
    (hr : 0 < r) (ht : 0 < t) (hu : 3*r+u ≤ 2^j*t) (ha : 0 ≤ a)
    (hb : 8*(a+3)*(16:ℝ)^j ≤ b) (hx : ∀ i, root i ∈ X i)
    (c m : V → ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hin : ∀ z J, (∀ i ∈ J, root i = z) →
      ∑ i ∈ J, Real.exp (coverSize (box r) (X i)) * c i ≤ R)
    (hm : ∀ i, 0 ≤ m i)
    (hp : ∀ i, m i ≤ C * Real.exp ((coverSize (box r) (X i):ℝ)/2) * c i)
    (hs : 3 * (price b r u j a C * R) ≤ siteReserve 4 t) :
    let Y := fun i => project o u (X i)
    let K := price b r u j a C
    KoteckyPreissCondition (plaquetteGraph (Packet.reads Y))
      (fun p => ((-Packet.budget Y m p : ℝ) : ℂ))
        (Packet.total Y (Packet.allowance Y (K*R))) ∧
    (∀ S, 0 ≤ Packet.remainder Y m S) ∧
    ∀ z, ∑ S ∈ clusters Y with z ∈ footprint Y S,
      weight t (a+1) (footprint Y S) * Packet.remainder Y m S ≤
        3 * (K * R) / siteReserve 4 t * (K * R) := by
  intro Y K
  have ha' : 0 ≤ a+1 := by positivity
  have hb' : 8*(a+1+2)*((2:ℝ)^4)^j ≤ b := by norm_num; linarith
  have hK : 0 ≤ K := anchorCost_nonneg _ _ _ _ _ _ hC
  refine site_test Y (weight t (a+1))
    (fun _ => Real.one_le_exp (mul_nonneg ha' (Nat.cast_nonneg _))) ((covers ht).exp_weight ha')
    (fun i => project_nonempty o ⟨_, hx i⟩) (siteReserve_pos 4 t) (mul_nonneg hK hR) hs hm ?_
  intro z
  exact anchored_project o hr ht hu ha' hb' univ root X (fun i _ => hx i) c m hR hC hin
    (fun i _ => hm i) (fun i _ => hp i) z

variable [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace H]
    {m : V → ℝ} {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure ν]
    [FiniteDimensional ℝ E]

/-- A representation near a single field. Only labels appearing
in S are tested. The noise measure in the chart can differ from
the original one. -/
def JointChart (Y : V → Finset (Torus n)) (μ : Measure Ω) (ν : Measure Λ)
    (f : V → Ω → Θ → ℝ) (m : V → ℝ) (t : ℕ)
    (S : Finset (Packet.Label Y)) (e : E → Θ) (x : E) : Prop :=
  ∃ (s : Set E) (g : V → Λ → E → ℝ), IsOpen s ∧ x ∈ s ∧
    (∀ i ∈ S.biUnion Subtype.val, ∀ y ∈ s, Measurable fun w => f i w (e y)) ∧
    (∀ y ∈ s, ∀ p ∈ S, ∃ T : Λ → Ω, MeasurePreserving T ν μ ∧
      ∀ᵐ w ∂ν, ∀ i ∈ p.val, f i (T w) (e y) = g i w y) ∧
    ∀ i ∈ S.biUnion Subtype.val, ∀ y ∈ s, (Measurable fun w => g i w y) ∧
      ∀ w, ContDiffAt ℝ 5 (g i w) y ∧
        taylorSize 5 (radius t (coverSize (box t) (footprint Y S))) (g i w) y ≤ m i

/-- At each term test just the desired derivative, at its own point
and in its own chart. Each packet has a common representative for
all its factors. -/
theorem nonlinear_sum (Y : V → Finset (Torus n)) (f : V → Ω → Θ → ℝ)
    (hm : ∀ i, 0 ≤ m i) {A : Packet.Label Y → ℝ} {L : ℝ}
    (hk : KoteckyPreissCondition (plaquetteGraph (Packet.reads Y))
      (fun p => ((-Packet.budget Y m p : ℝ) : ℂ)) A)
    (hn : ∀ S, 0 ≤ Packet.remainder Y m S)
    {T : Finset (Finset (Packet.Label Y))}
    (hit : ∑ S ∈ T, weight t (a+1) (footprint Y S) * Packet.remainder Y m S ≤ L)
    (J : Finset (Finset (Packet.Label Y))) (hJ : J ⊆ T)
    (e : Finset (Packet.Label Y) → E → Θ)
    (v : Finset (Packet.Label Y) → E) (l : Finset (Packet.Label Y) → ℕ)
    (test : ∀ S ∈ J, l S ≤ 5 ∧ JointChart Y μ ν f m t S (e S) (v S)) :
    ∑ S ∈ J, weight t a (footprint Y S) *
      ‖iteratedFDeriv ℝ (l S) (Packet.nonlinear Y μ f S ∘ e S) (v S)‖ ≤
      changeCost t * L := by
  have hh : ∑ S ∈ J, weight t (a+1) (footprint Y S) * Packet.remainder Y m S ≤ L :=
    (sum_le_sum_of_subset_of_nonneg hJ
      (fun S _ _ => mul_nonneg (Real.exp_pos _).le (hn S))).trans hit
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (changeCost_pos t).le)
  rw [mul_sum]
  apply sum_le_sum
  intro S hS
  obtain ⟨hl,s,g,hs,hv,hf,hT,hg⟩ := test S hS
  have hd := (Packet.nonlinear_chart Y f S (e S) g hs hv (radius_pos t _) hm hk hf hT hg).2
  apply le_trans (mul_le_mul_of_nonneg_left (change_anchor hl (hn S) hd)
    (show 0 ≤ weight t a (footprint Y S) from (Real.exp_pos _).le))
  rw [weight, weight, add_mul, one_mul, Real.exp_add]
  exact le_of_eq (by ring)

omit [FiniteDimensional ℝ E] [Fintype V] in
private theorem means (o : Fine b n) (root : V → Fine b n)
    (X : V → Finset (Fine b n)) (Y : V → Finset (Torus n))
    (hr : 0 < r) (ht : 0 < t) (hu : 3*r+u ≤ 2^j*t) (ha : 0 ≤ a)
    (hb : 8*(a+3)*(16:ℝ)^j ≤ b)
    (c : V → ℝ) (hR : 0 ≤ R)
    (hin : ∀ z J, (∀ i ∈ J, root i = z) →
      ∑ i ∈ J, Real.exp (coverSize (box r) (X i)) * c i ≤ R)
    (hc : ∀ i, 0 ≤ c i) (hD : 1 ≤ D) (hDb : D ≤ b)
    (P : Measure (Torus n → H)) (U : V → (Torus n → H) → Θ → ℝ)
    (z : Torus n) (I : Finset V) (hI : ∀ i ∈ I, cell o (root i) = z)
    (q : V → Measure Ω) [∀ i, IsFiniteMeasure (q i)]
    (f : V → Ω → F → ℝ) (g : V → Ω → E → F) (e : V → E → Θ)
    (x : V → E) (k : V → ℕ) (s : V → Set E) (B : V → Ω → ℝ)
    (h : ∀ i ∈ I, Y i ⊆ project o u (X i) ∧ (q i).real Set.univ ≤ 1 ∧ s i ∈ 𝓝 (x i) ∧ k i ≤ 5 ∧
      DominatedJets (q i) (fun w => f i w ∘ g i w) (s i) 5 (B i) ∧
      Chart (q i) (f i) (g i) (x i) (c i) D b p (coverSize (box r) (X i)) ∧
      Packet.mean P U i ∘ e i =ᶠ[𝓝 (x i)]
        fun y => ∫ w, f i w (g i w y) ∂q i) :
    ∑ i ∈ I, weight t a (Y i) *
      ‖iteratedFDeriv ℝ (k i) (Packet.mean P U i ∘ e i) (x i)‖ ≤ gain D p a j b * R := by
  have hb' : 4*a*(16:ℝ)^j ≤ b :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : 4*a ≤ 8*(a+3)) (by positivity)) hb
  apply le_trans _ (grouped (p := p) root o X Y ha hr ht hu hb' hD hDb c hR hin z I hI
    q f g x k s B ?_)
  · apply sum_le_sum
    intro i hi
    have heq := (h i hi).2.2.2.2.2.2
    rw [(heq.iteratedFDeriv ℝ (k i)).eq_of_nhds]
    exact le_rfl
  · intro i hi
    obtain ⟨hy,hq,hx',hi',hd,hc',-⟩ := h i hi
    exact ⟨hy,hc i,hq,hx',hi',hd,hc'⟩

/-- The spatial norm estimate for a full regular integration. The
identity of the log integral is pointwise and does not depend on
the choice of test charts. The first sum is over projected anchors.
The second may use every cluster meeting the chosen coarse site.

The same input and output spatial exponent is obtained at a = 1.
Only the quadratic coefficient pays for the enlarged read volumes.
The mean test may incorporate a cutoff in its measure, provided it
computes the actual mean on a neighborhood of the test point. -/
theorem integrate (o : Fine b n) (root : V → Fine b n)
    (X : V → Finset (Fine b n)) (Y : V → Finset (Torus n))
    (hY : Y = fun i => project o u (X i))
    (hr : 0 < r) (ht : 0 < t) (hu : 3*r+u ≤ 2^j*t) (ha : 0 ≤ a)
    (hb : 8*(a+3)*(16:ℝ)^j ≤ b) (hx : ∀ i, root i ∈ X i)
    (c m : V → ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hin : ∀ z J, (∀ i ∈ J, root i = z) →
      ∑ i ∈ J, Real.exp (coverSize (box r) (X i)) * c i ≤ R)
    (hc : ∀ i, 0 ≤ c i) (hm : ∀ i, 0 ≤ m i)
    (hp : ∀ i, m i ≤ C * Real.exp ((coverSize (box r) (X i):ℝ)/2) * c i)
    (hs : 3 * (price b r u j a C * R) ≤ siteReserve 4 t)
    (ρ : Measure H) [IsProbabilityMeasure ρ] (base : H)
    (U : V → (Torus n → H) → Θ → ℝ) (v₀ : Θ)
    (hρ : ∀ i, Measurable fun w => U i w v₀)
    (hlocal : ∀ i w w', (∀ z ∈ Y i, w z = w' z) → U i w v₀ = U i w' v₀)
    (hval : ∀ i w, |U i w v₀| ≤ m i)
    (hD : 1 ≤ D) (hDb : D ≤ b)
    (z : Torus n) (I : Finset V) (hI : ∀ i ∈ I, cell o (root i) = z)
    (q : V → Measure Ω) [∀ i, IsFiniteMeasure (q i)]
    (f : V → Ω → F → ℝ) (g : V → Ω → E → F) (e : V → E → Θ)
    (x : V → E) (k : V → ℕ) (s : V → Set E) (B : V → Ω → ℝ)
    (h : ∀ i ∈ I, (q i).real Set.univ ≤ 1 ∧ s i ∈ 𝓝 (x i) ∧ k i ≤ 5 ∧
      DominatedJets (q i) (fun w => f i w ∘ g i w) (s i) 5 (B i) ∧
      Chart (q i) (f i) (g i) (x i) (c i) D b p (coverSize (box r) (X i)) ∧
      Packet.mean (Measure.pi fun _ : Torus n => ρ) U i ∘ e i =ᶠ[𝓝 (x i)]
        fun y => ∫ w, f i w (g i w y) ∂q i)
    (J : Finset (Finset (Packet.Label Y))) (hJ : ∀ S ∈ J, S ∈ clusters Y ∧ z ∈ footprint Y S)
    (e' : Finset (Packet.Label Y) → E → Θ)
    (v : Finset (Packet.Label Y) → E) (l : Finset (Packet.Label Y) → ℕ)
    (test : ∀ S ∈ J, l S ≤ 5 ∧
      JointChart Y (Measure.pi fun _ : Torus n => ρ) ν U m t S (e' S) (v S)) :
    let P := Measure.pi fun _ : Torus n => ρ
    (0 < ∫ w, Real.exp (∑ i, U i w v₀) ∂P) ∧
    Real.log (∫ w, Real.exp (∑ i, U i w v₀) ∂P) =
      (∑ i, Packet.mean P U i v₀) + ∑ S ∈ clusters Y, Packet.nonlinear Y P U S v₀ ∧
    (∑ i ∈ I, weight t a (Y i) *
      ‖iteratedFDeriv ℝ (k i) (Packet.mean P U i ∘ e i) (x i)‖) +
    (∑ S ∈ J, weight t a (footprint Y S) *
      ‖iteratedFDeriv ℝ (l S) (Packet.nonlinear Y P U S ∘ e' S) (v S)‖) ≤
      gain D p a j b * R + secondCost t (price b r u j a C) * R^2 := by
  subst Y
  let Y := fun i => project o u (X i)
  obtain ⟨hk,hn,hh⟩ := packets o root X hr ht hu ha hb hx c m hR hC hin hm hp hs
  obtain ⟨hpos,he,-⟩ := Packet.integrate_point Y ρ U base v₀
    (fun i => project_nonempty o ⟨_,hx i⟩) hk hρ hlocal hval
  have hd := nonlinear_sum Y U hm hk hn (hh z) J
    (fun S h => mem_filter.mpr (hJ S h)) e' v l test
  refine ⟨hpos,he,add_le_add ?_ (hd.trans_eq (by unfold secondCost; ring))⟩
  exact means o root X Y hr ht hu ha hb c hR hin hc hD hDb _ U z I hI q f g e x k s B
    (p := p) (fun i hi => ⟨Subset.rfl,h i hi⟩)

/-- Insert the selected family M into a nonzero background. Only
this family needs a linear chart estimate and an incoming anchored
bound. All labels, including the background, enter the full hit
test and the joint packet integrals. Take c zero off M. -/
theorem integrate_marked (M : Finset V) {δ : ℝ} (o : Fine b n) (root : V → Fine b n)
    (X : V → Finset (Fine b n)) (Y : V → Finset (Torus n))
    (hY : ∀ i ∈ M, Y i = project o u (X i)) (hne : ∀ i, (Y i).Nonempty)
    (hr : 0 < r) (ht : 0 < t) (hu : 3*r+u ≤ 2^j*t) (ha : 0 ≤ a)
    (hb : 8*(a+3)*(16:ℝ)^j ≤ b) (hx : ∀ i ∈ M, root i ∈ X i)
    (c m : V → ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hin : ∀ z J, (∀ i ∈ J, root i = z) →
      ∑ i ∈ J, Real.exp (coverSize (box r) (X i)) * c i ≤ R)
    (hc : ∀ i, 0 ≤ c i) (hm : ∀ i, 0 ≤ m i)
    (hp : ∀ i ∈ M, m i ≤ C * Real.exp ((coverSize (box r) (X i):ℝ)/2) * c i)
    (hδ : price b r u j a C * R ≤ δ) (hs : 6 * δ ≤ siteReserve 4 t)
    (hit : ∀ y, ∑ i : V with y ∈ Y i,
      weight t (a+1) (Y i) * m i * Real.exp ((Y i).card * siteReserve 4 t) ≤ δ)
    (ρ : Measure H) [IsProbabilityMeasure ρ] (base : H)
    (U : V → (Torus n → H) → Θ → ℝ) (v₀ : Θ)
    (hρ : ∀ i, Measurable fun w => U i w v₀)
    (hlocal : ∀ i w w', (∀ z ∈ Y i, w z = w' z) → U i w v₀ = U i w' v₀)
    (hval : ∀ i w, |U i w v₀| ≤ m i)
    (hD : 1 ≤ D) (hDb : D ≤ b)
    (z : Torus n) (I : Finset V) (hM : I ⊆ M) (hI : ∀ i ∈ I, cell o (root i) = z)
    (q : V → Measure Ω) [∀ i, IsFiniteMeasure (q i)]
    (f : V → Ω → F → ℝ) (g : V → Ω → E → F) (e : V → E → Θ)
    (x : V → E) (k : V → ℕ) (s : V → Set E) (B : V → Ω → ℝ)
    (h : ∀ i ∈ I, (q i).real Set.univ ≤ 1 ∧ s i ∈ 𝓝 (x i) ∧ k i ≤ 5 ∧
      DominatedJets (q i) (fun w => f i w ∘ g i w) (s i) 5 (B i) ∧
      Chart (q i) (f i) (g i) (x i) (c i) D b p (coverSize (box r) (X i)) ∧
      Packet.mean (Measure.pi fun _ : Torus n => ρ) U i ∘ e i =ᶠ[𝓝 (x i)]
        fun y => ∫ w, f i w (g i w y) ∂q i)
    (J : Finset (Finset (Packet.Label Y)))
    (hJ : ∀ S ∈ J, S ∈ clusters Y ∧ z ∈ footprint Y S ∧ ¬Disjoint (Packet.factors Y S) M)
    (e' : Finset (Packet.Label Y) → E → Θ)
    (v : Finset (Packet.Label Y) → E) (l : Finset (Packet.Label Y) → ℕ)
    (test : ∀ S ∈ J, l S ≤ 5 ∧
      JointChart Y (Measure.pi fun _ : Torus n => ρ) ν U m t S (e' S) (v S)) :
    let P := Measure.pi fun _ : Torus n => ρ
    Real.log ((∫ w, Real.exp (∑ i, U i w v₀) ∂P) /
      (∫ w, Real.exp (∑ i, Packet.remove U M i w v₀) ∂P)) =
      (∑ i ∈ M, Packet.mean P U i v₀) +
        ∑ S ∈ clusters Y with ¬Disjoint (Packet.factors Y S) M, Packet.nonlinear Y P U S v₀ ∧
    (∑ i ∈ I, weight t a (Y i) *
      ‖iteratedFDeriv ℝ (k i) (Packet.mean P U i ∘ e i) (x i)‖) +
    (∑ S ∈ J, weight t a (footprint Y S) *
      ‖iteratedFDeriv ℝ (l S) (Packet.nonlinear Y P U S ∘ e' S) (v S)‖) ≤
      (gain D p a j b + 12 * changeCost t * δ * price b r u j a C / siteReserve 4 t) * R := by
  have ha' : 0 ≤ a+1 := by positivity
  have hb' : 8*(a+1+2)*((2:ℝ)^4)^j ≤ b := by norm_num; linarith
  have hw (S : Finset (Torus n)) : 1 ≤ weight t (a+1) S :=
    Real.one_le_exp (mul_nonneg ha' (Nat.cast_nonneg _))
  have hK : 0 ≤ price b r u j a C := anchorCost_nonneg _ _ _ _ _ _ hC
  have he := mul_nonneg hK hR
  have hsel (y) : ∑ i ∈ M with y ∈ Y i,
      weight t (a+1) (Y i) * m i * Real.exp ((Y i).card * siteReserve 4 t) ≤
      price b r u j a C * R := by
    refine le_trans ?_ (anchored_project o hr ht hu ha' hb' M root X hx c m hR hC hin
      (fun i _ => hm i) hp y)
    apply le_of_eq
    refine sum_congr (filter_congr ?_) ?_
    · intro i hi
      rw [hY i hi]
    · intro i hi
      rw [hY i (mem_filter.mp hi).1]
  have hδ' := he.trans hδ
  obtain ⟨hk,hn,-⟩ := site_test Y _ hw ((covers ht).exp_weight ha') hne
    (siteReserve_pos 4 t) hδ' (by linarith) hm hit
  have hh := selected_test Y _ hw ((covers ht).exp_weight ha') M hne
    (siteReserve_pos 4 t) he hδ hs hm hit hsel z
  have hd := nonlinear_sum Y U hm hk hn hh J
    (fun S h => mem_filter.mpr (hJ S h)) e' v l test
  refine ⟨Packet.log_ratio Y ρ M U base v₀ hne hk hρ hlocal hval, ?_⟩
  rw [add_mul]
  refine add_le_add ?_ (hd.trans_eq (by ring))
  exact means o root X Y hr ht hu ha hb c hR hin hc hD hDb _ U z I hI q f g e x k s B
    (p := p) (fun i hi => ⟨(hY i (hM hi)).subset,h i hi⟩)

/-- An explicit sufficient smallness threshold for the full input
when estimating the response to a marked part. -/
theorem marked_threshold {q K δ : ℝ} (hq : q ≤ 1/4) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (h : δ ≤ siteReserve 4 t / (6 + 48 * changeCost t * K)) :
    6 * δ ≤ siteReserve 4 t ∧
      q + 12 * changeCost t * δ * K / siteReserve 4 t ≤ 1/2 := by
  have hc := changeCost_pos t
  have hv := siteReserve_pos 4 t
  have hh := (le_div_iff₀' (by positivity : 0 < 6 + 48 * changeCost t * K)).mp h
  have h₁ : 6*δ ≤ siteReserve 4 t := by
    linarith only [hh,show 0 ≤ changeCost t * K * δ by positivity]
  have h₂ : 12 * changeCost t * δ * K / siteReserve 4 t ≤ 1/4 :=
    (div_le_iff₀ hv).mpr (by linarith only [hh,hδ])
  exact ⟨h₁,by linarith only [h₂,hq]⟩

/-- A positive threshold even when the nonlinear price vanishes. -/
def threshold (t : ℕ) (K : ℝ) :=
  siteReserve 4 t / (1 + 3*K + 12*changeCost t*K^2)

theorem threshold_pos {K : ℝ} (hK : 0 ≤ K) (t : ℕ) : 0 < threshold t K := by
  have := changeCost_pos t
  exact div_pos (siteReserve_pos 4 t) (by positivity)

theorem within_threshold {K q : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hq : q ≤ 1/4)
    (hs : R ≤ threshold t K) :
    3 * (K * R) ≤ siteReserve 4 t ∧ q * R + secondCost t K * R^2 ≤ R/2 := by
  have hc := changeCost_pos t
  have hv := siteReserve_pos 4 t
  have hh := (le_div_iff₀' (by positivity : 0 < 1 + 3*K + 12*changeCost t*K^2)).mp hs
  have h₁ : 3*(K*R) ≤ siteReserve 4 t := by
    linarith only [hh,hR,show 0 ≤ changeCost t*K^2*R by positivity]
  have h₂ : secondCost t K * R ≤ 1/4 := by
    rw [secondCost,div_mul_eq_mul_div,div_le_iff₀ hv]
    linarith only [hh,hR,mul_nonneg hK hR]
  exact ⟨h₁,by linarith only [mul_le_mul_of_nonneg_right h₂ hR,
    mul_le_mul_of_nonneg_right hq hR]⟩

/-- The block side can be fixed before any cover radii satisfying the
geometric ratio, the price of chart derivatives on products, and the
periods of the torus. -/
theorem eventually_contracting (D : ℝ) (p : ℕ) (a : ℝ) (j : ℕ) :
    ∀ᶠ b : ℕ in atTop, D ≤ b ∧ 8*(a+3)*16^j ≤ b ∧
      ∀ (r t u : ℕ) (C : ℝ), 0 ≤ C →
      let K := price b r u j a C
      0 < threshold t K ∧
      ∀ R, 0 ≤ R → R ≤ threshold t K →
        3*(K*R) ≤ siteReserve 4 t ∧ gain D p a j b * R + secondCost t K * R^2 ≤ R/2 := by
  filter_upwards [eventually_gain D p a j (by norm_num : (0:ℝ) < 1/4),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8*(a+3)*16^j))] with b hb hb'
  refine ⟨hb.1,hb',fun r t u C hC => ?_⟩
  have hK : 0 ≤ price b r u j a C := anchorCost_nonneg _ _ _ _ _ _ hC
  exact ⟨threshold_pos hK t,fun _ hR => within_threshold hK hR hb.2.2.le⟩

end Mettapedia.QuantumTheory.YangMills.RegularBlockEstimate
