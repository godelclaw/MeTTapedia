import Mettapedia.Combinatorics.PolymerGas.CoverSelection
import Mettapedia.Combinatorics.PolymerGas.CoverEstimate

/-!
# Local estimates after a change of integration variables

Start with envelopes on the joint integrals over connected selections.
An additional cost on their flags may depend on the field. The estimates
preserve this cost through the extraction of the ordinary logarithm.
They control hits anywhere in a resulting component, including hits in
the ordinary part attached to a distant flag.
-/

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas.Selection

variable {V X A : Type*} [Fintype V] [DecidableEq V]
    (read : V → Finset X) (write : V → Finset A)

abbrev Ordinary := ↥(ordinary read write ∅)

def support (C : Ordinary read write) : Finset X := plaquetteSupport read C.val

def signed (w : Finset V → ℝ) (C : Ordinary read write) : ℝ := w C.val

private theorem outside (w : Finset V → ℝ) (B : Finset X) :
    regularPartition (support read write) (signed read write w) B =
    partitionFunction (plaquetteGraph (plaquetteSupport read)) w (ordinary read write B) := by
  let f : Ordinary read write → Finset V := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  let U := univ.filter fun i => Disjoint (support read write i) B
  have he : U.image f = ordinary read write B := by
    ext C
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨hc,ht,-⟩ := mem_filter.mp i.property
      exact mem_filter.mpr ⟨hc,ht,(mem_filter.mp hi).2⟩
    · intro h
      obtain ⟨hc,ht,hd⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨⟨C,mem_filter.mpr ⟨hc,ht,disjoint_empty_right _⟩⟩,
        mem_filter.mpr ⟨mem_univ _,hd⟩,rfl⟩
  have ht : (ordinary read write B).powerset = U.powerset.image (fun J => J.image f) :=
    he ▸ powerset_image (s := U) (f := f)
  unfold regularPartition partitionFunction
  rw [ht, sum_image (Finset.image_injective hf).injOn]
  apply sum_congr rfl
  intro I _
  have hc : IsCompatible (plaquetteGraph (support read write)) I ↔
      IsCompatible (plaquetteGraph (plaquetteSupport read)) (I.image f) := by
    constructor
    · intro h i hi j hj hadj
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
      exact h p hp q hq ⟨fun h => hadj.1 (congrArg f h), hadj.2⟩
    · intro h p hp q hq hadj
      exact h (f p) (mem_image_of_mem f hp) (f q) (mem_image_of_mem f hq)
        ⟨fun h => hadj.1 (hf h), hadj.2⟩
  rw [prod_image hf.injOn, if_congr hc rfl rfl]
  rfl

variable [Fintype X]

private theorem ordinary_nonempty (hne : ∀ i, (read i).Nonempty)
    (C : Ordinary read write) : (support read write C).Nonempty :=
  plaquetteSupport_nonempty read hne (mem_filter.mp (mem_filter.mp C.property).1).2

def attached {Y C : Type*} [Fintype Y] [DecidableEq Y]
    (G : CoverGas A X C) (r : Y → Finset X) (v : Y → ℝ) :=
  (CoverGas.withRegular r v G).dress

private theorem combine {Y C : Type*} [Fintype Y] [DecidableEq Y]
    (G : CoverGas A X C) (r : Y → Finset X) (v : Y → ℝ)
    (hr : ∀ i, (r i).Nonempty) (hg : ∀ i ∈ G.pool, (G.foot i).Nonempty)
    (hp : ∀ L, 0 < partitionFunction (plaquetteGraph r) v L) (S : Finset A) (B : Finset X) :
    regularPartition r v B * (attached G r v).total S B =
    ∑ I ∈ G.covers S B, (∏ i ∈ I, G.weight i) * regularPartition r v (B ∪ I.biUnion G.foot) := by
  simpa only [one_mul, attached, CoverGas.total] using
    CoverGas.sum_with_regular r v G hr hg hp S B (fun _ => 1)

/-- The regular logs are extracted with their actual
normalization. A flag can still affect ordinary packets through exclusion. -/
theorem reconstruct (w : Finset V → ℝ) (hne : ∀ i, (read i).Nonempty)
    (hp : ∀ L, 0 < partitionFunction (plaquetteGraph (support read write))
      (signed read write w) L) (S : Finset A) (B : Finset X) :
    expansion read write w S B =
    Real.exp (∑ T ∈ connectedPlaquettes (support read write) with
      Disjoint (plaquetteSupport (support read write) T) B,
        regularLog (support read write) (signed read write w) T) *
      (attached (forced read write w) (support read write) (signed read write w)).total S B := by
  rw [sum_regularLog _ _ hp,
    Real.exp_log (show 0 < regularPartition (support read write) (signed read write w) B from hp _)]
  rw [combine (forced read write w) _ _ (ordinary_nonempty read write hne) _ hp]
  · exact sum_congr rfl fun I _ => congrArg (fun z => (∏ C ∈ I, w C) * z)
      (outside read write w _).symm
  · exact fun C hc => plaquetteSupport_nonempty read hne
      (mem_filter.mp (mem_filter.mp hc).1).2

section Connected

variable (W : Finset X → ℝ) (hw : ∀ U, 1 ≤ W U)
    (hu : ∀ U T, ¬Disjoint U T → W (U ∪ T) ≤ W U * W T)

def reserve (σ : ℝ) (U : Finset X) := W U * Real.exp (U.card * σ)

include hw in
omit [Fintype X] in
theorem reserve_one {σ : ℝ} (hs : 0 ≤ σ) (U : Finset X) :
    1 ≤ reserve W σ U :=
  one_le_mul_of_one_le_of_one_le (hw U) (Real.one_le_exp (by positivity))

include hw hu in
omit [Fintype X] in
theorem reserve_union {σ : ℝ} (hs : 0 ≤ σ) (U T : Finset X) (h : ¬Disjoint U T) :
    reserve W σ (U ∪ T) ≤ reserve W σ U * reserve W σ T := by
  unfold reserve
  rw [mul_mul_mul_comm (W U), ← Real.exp_add, ← add_mul]
  have hc : ((U ∪ T).card : ℝ) ≤ U.card + (T.card : ℝ) := by
    exact_mod_cast card_union_le U T
  exact mul_le_mul (hu U T h) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hs))
    (Real.exp_pos _).le (mul_nonneg (zero_le_one.trans (hw U)) (zero_le_one.trans (hw T)))

include hw hu in
omit [Fintype X] in
/-- One spatial hit estimate for all connected labels. -/
theorem hit {δ : ℝ} {a : V → ℝ} (ha : ∀ i, 0 ≤ a i)
    (h : ∀ x, ∑ i : V with x ∈ read i,
      W (read i) * a i * Real.exp ((read i).card * δ) ≤ δ) (x : X) :
    ∑ C ∈ connectedPlaquettes read with x ∈ plaquetteSupport read C,
      W (plaquetteSupport read C) * ∏ i ∈ C, a i ≤ δ := by
  let b := fun i => W (read i) * a i
  have hb i : 0 ≤ b i := mul_nonneg (zero_le_one.trans (hw _)) (ha _)
  have bd := connectedWeight_le_of_neighbor_sum (plaquetteGraph read) hb
    (neighbor_le_of_hits read hb h (fun i => le_rfl)) univ
  have hn (C : Finset V) : 0 ≤ W (plaquetteSupport read C) * ∏ i ∈ C, a i :=
    mul_nonneg (zero_le_one.trans (hw _)) (prod_nonneg fun i _ => ha i)
  apply (sum_le_of_hits _ (univ.filter fun i => x ∈ read i) (fun C i => i ∈ C)
      (fun C _ => hn C) ?_).trans
  · apply le_trans _ (h x)
    refine sum_le_sum fun i _ => le_trans ?_ (bd i)
    unfold connectedWeight
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (s := ((connectedPlaquettes read).filter fun C => x ∈ plaquetteSupport read C).filter
        fun C => i ∈ C) ?_
      (fun C _ _ => prod_nonneg fun i _ => hb i))
    · apply sum_le_sum
      intro C hC
      have hc := (mem_filter.mp (mem_filter.mp hC).1).1
      unfold b
      rw [prod_mul_distrib]
      exact mul_le_mul_of_nonneg_right (connected_footprint_le W read hw hu C hc)
        (prod_nonneg fun i _ => ha i)
    · intro C hC
      obtain ⟨hC,hi⟩ := mem_filter.mp hC
      exact (mem_rootedFamily _).mpr ⟨subset_univ _,hi,
        (mem_filter.mp (mem_filter.mp hC).1).2⟩
  · intro C hC
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (mem_filter.mp hC).2
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,hi⟩

end Connected

section Envelope

variable (W : Finset X → ℝ) (hw : ∀ U, 1 ≤ W U)
    (hu : ∀ U T, ¬Disjoint U T → W (U ∪ T) ≤ W U * W T)

def price (a : V → ℝ) (C : Finset V) := ∏ i ∈ C, a i

omit [Fintype X] [Fintype V] [DecidableEq V] in
private theorem price_nonneg {a : V → ℝ} (ha : ∀ i, 0 ≤ a i) (C : Finset V) :
    0 ≤ price a C := prod_nonneg fun i _ => ha i

omit [Fintype X] in
private theorem reserve_add (s t : ℝ) (U : Finset X) (v : ℝ) :
    reserve W s U * v * Real.exp (U.card * t) = reserve W (s+t) U * v := by
  unfold reserve
  rw [mul_add, Real.exp_add]
  ring

include hw hu in
omit [Fintype X] in
private theorem subhit {a : V → ℝ} (ha : ∀ i, 0 ≤ a i)
    {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ x, ∑ i : V with x ∈ read i, reserve W (5*δ) (read i) * a i ≤ δ)
    (L : Finset (Finset V)) (hl : L ⊆ connectedPlaquettes read) (x : X) :
    ∑ C ∈ L with x ∈ plaquetteSupport read C,
      reserve W (4*δ) (plaquetteSupport read C) * price a C ≤ δ := by
  have hs : 0 ≤ 4 * δ := by positivity
  have hn := reserve_one W hw hs
  have hh := hit read _ hn (reserve_union W hw hu hs) (δ := δ) ha
    (by
      intro y
      apply le_trans _ (h y)
      apply sum_le_sum
      intro i _
      rw [reserve_add, show 4*δ+δ = 5*δ by ring]) x
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hl)
    (fun C _ _ => mul_nonneg (zero_le_one.trans (hn _)) (price_nonneg ha C))).trans hh

omit [Fintype X] [Fintype V] [DecidableEq V] in
private theorem from_subtype (L : Finset (Finset V)) (f : Finset V → ℝ)
    (p : Finset V → Prop) [DecidablePred p] :
    ∑ C : ↥L with p C.val, f C.val = ∑ C ∈ L with p C, f C := by
  rw [sum_filter, sum_filter, sum_subtype (F := inferInstanceAs (Fintype ↥L))
    L (p := fun C => C ∈ L) (fun _ => Iff.rfl)]

def logPrice (a : V → ℝ) (T : Finset (Ordinary read write)) :=
  |regularLog (support read write) (-(signed read write (price a))) T|

omit [Fintype X] in
private theorem single_cost {Y : Type*} [DecidableEq Y] (r : Y → Finset X)
    (hw : ∀ U, 1 ≤ W U) (i : Y) :
    footprintWeight W r hw 0 le_rfl {i} = W (r i) := by
  simp only [footprintWeight, SubsetExpansion.supportCardinalityCostWeight,
    zero_mul, zero_add, sum_singleton]
  exact Real.exp_log (lt_of_lt_of_le zero_lt_one (hw _))

include hw hu in
omit [Fintype X] in
private theorem cover_cost {Y : Type*} [Fintype Y] [DecidableEq Y] (r : Y → Finset X)
    (T : Finset Y) (ht : T ∈ connectedPlaquettes r) :
    W (plaquetteSupport r T) ≤ footprintWeight W r hw 0 le_rfl T := by
  apply (connected_footprint_le W r hw hu T ht).trans
  unfold footprintWeight SubsetExpansion.supportCardinalityCostWeight
  dsimp only
  rw [zero_mul, zero_add, Real.exp_sum]
  exact le_of_eq (prod_congr rfl fun i _ =>
    (Real.exp_log (lt_of_lt_of_le zero_lt_one (hw _))).symm)

include hw hu in
private theorem log_bound {a : V → ℝ} (ha : ∀ i, 0 ≤ a i)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hne : ∀ i, (read i).Nonempty)
    (h : ∀ x, ∑ i : V with x ∈ read i, reserve W (5*δ) (read i) * a i ≤ δ) :
    let r := support read write
    (∀ x, ∑ T ∈ connectedPlaquettes r with x ∈ plaquetteSupport r T,
      reserve W (3*δ) (plaquetteSupport r T) * logPrice read write a T ≤ δ) ∧
    ∀ v, (∀ i, |v i| ≤ signed read write (price a) i) →
      (∀ L, 0 < partitionFunction (plaquetteGraph r) v L) ∧
      (∀ T, |regularLog r v T| ≤ logPrice read write a T) ∧
      ∀ T ∈ connectedPlaquettes r, |logCorrection r v T| ≤ 2 * logPrice read write a T := by
  let r := support read write
  have hs : 0 ≤ 3 * δ := by positivity
  have hn := reserve_one W hw hs
  let u := footprintWeight (reserve W (3*δ)) r hn 0 le_rfl
  have hh (x : X) : ∑ i : Ordinary read write with x ∈ r i,
      u {i} * signed read write (price a) i * Real.exp ((r i).card * δ) ≤ δ := by
    have hh := subhit read W hw hu ha hd h (ordinary read write ∅)
      (filter_subset ..) x
    rw [← from_subtype] at hh
    apply le_trans _ hh
    apply sum_le_sum
    intro i _
    unfold u
    rw [single_cost, reserve_add, show 3*δ+δ = 4*δ by ring]
    exact le_rfl
  obtain ⟨hl,hm⟩ := regularLog_envelope r u (a := fun i => (r i).card * δ)
    (ordinary_nonempty read write hne) (fun i => price_nonneg ha i.val) hd hd' hh (fun _ => le_rfl)
  refine ⟨fun x => le_trans ?_ (hl x),hm⟩
  apply sum_le_sum
  intro T ht
  exact mul_le_mul_of_nonneg_right
    (cover_cost _ hn (reserve_union W hw hu hs) r T (mem_filter.mp ht).1) (abs_nonneg _)

end Envelope

section Flags

variable (W : Finset X → ℝ) (hw : ∀ U, 1 ≤ W U)
    (hu : ∀ U T, ¬Disjoint U T → W (U ∪ T) ≤ W U * W T)

-- The primary labels depend on the support geometry alone, so the weights can vary independently.
omit [Fintype X] in
private theorem preserve (G : CoverGas A X V) (w : V → ℝ) {P : Finset A → ℝ}
    (h0 : P ∅ = 1) (hp : ∀ D, 1 ≤ P D) (hm : ∀ D E, P (D ∪ E) ≤ P D * P E)
    {c : V → ℝ} (hc : ∀ i, P (G.tags i) * |w i| ≤ c i) (U : Finset V) :
    P (G.dress.tags U) * |∏ i ∈ U, w i| ≤ ∏ i ∈ U, c i := by
  have hn D := zero_le_one.trans (hp D)
  have he (T : Finset V) : P (T.biUnion G.tags) ≤ ∏ i ∈ T, P (G.tags i) := by
    induction T using Finset.induction_on with
    | empty => simp [h0]
    | @insert i T hi ih =>
      rw [biUnion_insert, prod_insert hi]
      exact (hm _ _).trans (mul_le_mul_of_nonneg_left ih (hn _))
  have hsub : P (G.marks U) ≤ ∏ i ∈ U, P (G.tags i) :=
    (he (G.primary U)).trans (prod_le_prod_of_subset_of_one_le₀ inter_subset_left (fun _ _ => hn _)
      (fun i _ _ => hp _))
  change P (G.marks U) * |∏ i ∈ U, w i| ≤ _
  rw [abs_prod]
  apply (mul_le_mul_of_nonneg_right hsub (prod_nonneg fun i _ => abs_nonneg (w i))).trans
  rw [← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => mul_nonneg (hn _) (abs_nonneg _)) fun i _ => hc i

include hw hu in
omit [Fintype X] in
private theorem after_join (G : CoverGas A X V)
    {δ : ℝ} {a : V → ℝ} (ha : ∀ i, 0 ≤ a i)
    (h : ∀ x, ∑ i : V with x ∈ G.foot i, reserve W δ (G.foot i) * a i ≤ δ) (x : X) :
    ∑ C ∈ G.dress.pool with x ∈ G.dress.foot C,
      W (G.dress.foot C) * ∏ i ∈ C, a i ≤ δ := by
  have hh := hit G.foot W hw hu ha (δ := δ) (fun y => by
    apply le_trans _ (h y)
    exact sum_le_sum fun i _ => le_of_eq (by unfold reserve; ring)) x
  exact (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (filter_subset G.admissible (connectedPlaquettes G.foot)))
    (fun C _ _ => mul_nonneg (zero_le_one.trans (hw _)) (price_nonneg ha C))).trans hh

omit [Fintype X] in
private theorem mixed_sum {C : Type*} (G : CoverGas A X C)
    (v : V → ℝ) (b : C → ℝ) (ρ : V → ℝ) (x : X) :
    let H := CoverGas.withRegular read v G
    (∑ i with x ∈ H.foot i, W (H.foot i) * CoverGas.mixedBound read G b ρ i) =
      (∑ i ∈ G.pool with x ∈ G.foot i, W (G.foot i) * b i) +
      2 * ∑ T ∈ connectedPlaquettes read with x ∈ plaquetteSupport read T,
        W (plaquetteSupport read T) * |regularLog read (-ρ) T| := by
  dsimp only
  rw [sum_filter, Fintype.sum_sum_type]
  congr 1
  · rw [sum_filter, sum_subtype (F := inferInstanceAs (Fintype ↥G.pool))
      G.pool (p := fun i => i ∈ G.pool) (fun _ => Iff.rfl)]
    rfl
  · rw [sum_filter, sum_subtype (F := inferInstanceAs (Fintype ↥(connectedPlaquettes read)))
      (connectedPlaquettes read)
      (p := fun T => T ∈ connectedPlaquettes read) (fun _ => Iff.rfl), mul_sum]
    apply sum_congr rfl
    intro T _
    simp only [CoverGas.withRegular, CoverGas.mixedBound, Sum.elim_inr, mul_ite, mul_zero,
      mul_left_comm (2:ℝ)]
    exact if_congr Iff.rfl rfl rfl

omit [Fintype X] in
private theorem mixed_nonneg {C : Type*} (G : CoverGas A X C)
    (b : C → ℝ) (ρ : V → ℝ) (hb : ∀ i, 0 ≤ b i)
    (i : CoverGas.Mixed read G) : 0 ≤ CoverGas.mixedBound read G b ρ i := by
  cases i with
  | inl i => exact hb _
  | inr T => exact mul_nonneg (by norm_num) (abs_nonneg _)

omit [Fintype X] in
private theorem pay {C : Type*} (G : CoverGas A X C) (u : C → ℝ) {v ρ : V → ℝ} {b : C → ℝ}
    {P : Finset A → ℝ} (h0 : P ∅ = 1) (hp : ∀ D, 1 ≤ P D)
    (hm : ∀ D E, P (D ∪ E) ≤ P D * P E)
    (hb : ∀ i ∈ G.pool, P (G.tags i) * |u i| ≤ b i)
    (hr : ∀ T ∈ connectedPlaquettes read, |logCorrection read v T| ≤
      2 * |regularLog read (-ρ) T|)
    (U : Finset (CoverGas.Mixed read G)) :
    P ((attached G read 0).tags U) * |(attached (G.reweight u) read v).weight U| ≤
      CoverGas.componentBound read G b ρ U := by
  refine preserve (CoverGas.withRegular read 0 G)
    (CoverGas.withRegular read v (G.reweight u)).weight h0 hp hm
    (c := CoverGas.mixedBound read G b ρ) ?_ U
  intro i
  cases i with
  | inl i => exact hb _ i.property
  | inr T =>
    change P ∅ * |logCorrection read v T.val| ≤ _
    rw [h0, one_mul]
    exact hr _ T.property

end Flags

def output (w : Finset V → ℝ) :=
  attached (forced read write w) (support read write) (signed read write w)

/-- The envelope has no field, joint integral, or flag cost as an argument. -/
def bound (a : V → ℝ) := CoverGas.componentBound (support read write)
  (forced read write 0) (price a) (signed read write (price a))

variable (W : Finset X → ℝ) (hw : ∀ U, 1 ≤ W U)
    (hu : ∀ U T, ¬Disjoint U T → W (U ∪ T) ≤ W U * W T)

include hw hu in
omit [Fintype X] in
private theorem attach_hit {C : Type*} (G : CoverGas A X C)
    (v : V → ℝ) (b : C → ℝ) (ρ : V → ℝ) (hb : ∀ i, 0 ≤ b i)
    {δ : ℝ} (hh : ∀ y, ∑ i ∈ G.pool with y ∈ G.foot i,
      reserve W (3*δ) (G.foot i) * b i ≤ δ)
    (hl : ∀ y, ∑ T ∈ connectedPlaquettes read with y ∈ plaquetteSupport read T,
      reserve W (3*δ) (plaquetteSupport read T) * |regularLog read (-ρ) T| ≤ δ)
    (x : X) :
    let D := attached G read v
    ∑ U ∈ D.pool with x ∈ D.foot U,
      W (D.foot U) * CoverGas.componentBound read G b ρ U ≤ 3 * δ := by
  refine after_join W hw hu (CoverGas.withRegular read v G)
    (mixed_nonneg read G b ρ hb) ?_ x
  intro y
  rw [mixed_sum read (reserve W (3*δ)) G v b ρ y]
  exact (add_le_add (hh y) (mul_le_mul_of_nonneg_left (hl y) (by norm_num : (0:ℝ) ≤ 2))).trans
    (by linarith)

include hw hu in
omit [Fintype X] in
private theorem final_hit {a : V → ℝ} (ha : ∀ i, 0 ≤ a i)
    {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ x, ∑ i : V with x ∈ read i, reserve W (5*δ) (read i) * a i ≤ δ)
    (hl : ∀ x, ∑ T ∈ connectedPlaquettes (support read write)
      with x ∈ plaquetteSupport (support read write) T,
        reserve W (3*δ) (plaquetteSupport (support read write) T) *
          logPrice read write a T ≤ δ)
    (x : X) :
    let D := output read write 0
    ∑ U ∈ D.pool with x ∈ D.foot U, W (D.foot U) * bound read write a U ≤ 3 * δ := by
  let G := forced read write (0 : Finset V → ℝ)
  let r := support read write
  let ρ := signed read write (price a)
  let v := signed read write 0
  have hh (y : X) : ∑ i ∈ G.pool with y ∈ G.foot i,
      reserve W (3*δ) (G.foot i) * price a i ≤ δ := by
    refine le_trans ?_ (subhit read W hw hu ha hd h G.pool (filter_subset ..) y)
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (price_nonneg ha i)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (zero_le_one.trans (hw _))
    exact mul_le_mul_of_nonneg_left (by linarith : 3*δ ≤ 4*δ) (Nat.cast_nonneg _)
  exact attach_hit r W hw hu G v (price a) ρ (price_nonneg ha) hh hl x

include hw hu in
/-- From the elementary hit test to normalized regular and exceptional
activities. The same envelopes work before choosing the background, the
cost on flag sets, the desired list of flags, and the exterior obstacle.
Only joint weights on connected selections have to satisfy the cost bound. -/
theorem update {a : V → ℝ} (ha : ∀ i, 0 ≤ a i)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hne : ∀ i, (read i).Nonempty)
    (h : ∀ x, ∑ i : V with x ∈ read i, reserve W (5*δ) (read i) * a i ≤ δ) :
    let r := support read write
    let D := output read write 0
    (∀ x, ∑ T ∈ connectedPlaquettes r with x ∈ plaquetteSupport r T,
      reserve W (3*δ) (plaquetteSupport r T) * logPrice read write a T ≤ δ) ∧
    (∀ x, ∑ U ∈ D.pool with x ∈ D.foot U, W (D.foot U) * bound read write a U ≤ 3*δ) ∧
    ∀ P : Finset A → ℝ, P ∅ = 1 → (∀ F, 1 ≤ P F) →
      (∀ F G, P (F ∪ G) ≤ P F * P G) →
      ∀ w : Finset V → ℝ, (∀ C ∈ connectedPlaquettes read,
        P (C.biUnion write) * |w C| ≤ price a C) →
      (∀ T, |regularLog r (signed read write w) T| ≤ logPrice read write a T) ∧
      (∀ U, P (D.tags U) * |(output read write w).weight U| ≤ bound read write a U) ∧
      ∀ S B, expansion read write w S B =
        Real.exp (∑ T ∈ connectedPlaquettes r with Disjoint (plaquetteSupport r T) B,
          regularLog r (signed read write w) T) * (output read write w).total S B := by
  obtain ⟨hl,hm⟩ := log_bound read write W hw hu ha hd hd' hne h
  refine ⟨hl, final_hit read write W hw hu ha hd h hl, ?_⟩
  intro P h0 hp he w hb
  have hg (C : Ordinary read write) :
      |signed read write w C| ≤ signed read write (price a) C := by
    obtain ⟨hc,ht,-⟩ := mem_filter.mp C.property
    have hh := hb C.val hc
    rw [ht, h0, one_mul] at hh
    exact hh
  obtain ⟨hpos,hlog,hc⟩ := hm _ hg
  refine ⟨hlog, ?_, reconstruct read write w hne hpos⟩
  exact pay (support read write) (forced read write 0) w (v := signed read write w) (b := price a)
    (ρ := signed read write (price a)) h0 hp he
    (fun C hC => hb C (mem_filter.mp hC).1) hc

end Mettapedia.Combinatorics.PolymerGas.Selection
