import Mettapedia.Combinatorics.PolymerGas.ConnectedWeight
import Mettapedia.Combinatorics.PolymerGas.PlaquetteExpansion
import Mettapedia.Combinatorics.PolymerGas.Exclusion

/-!
# Regrouping interactions attached to a prescribed cover

A primary object belongs to the pool of a cover gas. An optional
interaction can occur once if its footprint meets some primary
object. Optional interactions may overlap each other and may touch
several primary objects. Grouping by connected components produces a
new cover gas. The identity keeps an arbitrary function of the full
primary configuration outside the component weights. A weight may also
depend on the primary choices meeting its own footprint.
-/

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas.CoverGas

variable {A X V : Type*} [DecidableEq V] (G : CoverGas A X V)

/-- Primary objects in a mixed configuration. -/
def primary (U : Finset V) : Finset V := U ∩ G.pool

/-- Labels come only from the primary objects. -/
def marks (U : Finset V) : Finset A := (G.primary U).biUnion G.tags

def touches (v : V) (I : Finset V) : Prop :=
  ∃ i ∈ I, ¬Disjoint (G.foot v) (G.foot i)

/-- The hard-core and label exclusions apply only to primary objects.
Each additional object must touch a primary one directly. -/
def admissible (U : Finset V) : Prop :=
  (G.primary U : Set V).PairwiseDisjoint G.tags ∧
  (G.primary U : Set V).PairwiseDisjoint G.foot ∧
  ∀ v ∈ U, v ∉ G.pool → G.touches v (G.primary U)

theorem primary_nonempty {U : Finset V} (hU : G.admissible U) (hne : U.Nonempty) :
    (G.primary U).Nonempty := by
  obtain ⟨v, hv⟩ := hne
  by_cases h : v ∈ G.pool
  · exact ⟨v, mem_inter.mpr ⟨hv, h⟩⟩
  · obtain ⟨i, hi, _⟩ := hU.2.2 v hv h
    exact ⟨i, hi⟩

private theorem primary_union (Γ : Finset (Finset V)) :
    G.primary (Γ.biUnion id) = Γ.biUnion G.primary :=
  biUnion_inter Γ id G.pool

private theorem marks_union (Γ : Finset (Finset V)) :
    G.marks (Γ.biUnion id) = Γ.biUnion G.marks := by
  rw [marks, primary_union, biUnion_biUnion]
  rfl

private theorem primary_subset {Γ : Finset (Finset V)} {U : Finset V} (hU : U ∈ Γ) :
    G.primary U ⊆ G.primary (Γ.biUnion id) := by
  rw [primary_union]
  exact fun v hv => mem_biUnion.mpr ⟨U, hU, hv⟩

private theorem split_disjoint {Y : Type*} (f : V → Finset Y)
    {Γ : Finset (Finset V)} (hd : (Γ : Set (Finset V)).PairwiseDisjoint id) :
    (G.primary (Γ.biUnion id) : Set V).PairwiseDisjoint f ↔
      (∀ U ∈ Γ, (G.primary U : Set V).PairwiseDisjoint f) ∧
      (Γ : Set (Finset V)).PairwiseDisjoint (fun U => (G.primary U).biUnion f) := by
  constructor
  · intro h
    refine ⟨fun U hU => Set.Pairwise.mono (G.primary_subset hU) h, ?_⟩
    intro U hU W hW hUW
    change Disjoint ((G.primary U).biUnion f) ((G.primary W).biUnion f)
    rw [disjoint_biUnion_left]
    intro i hi
    rw [disjoint_biUnion_right]
    intro j hj
    exact h (G.primary_subset hU hi) (G.primary_subset hW hj)
      (fun he => disjoint_left.mp (hd hU hW hUW) (mem_inter.mp hi).1
        (he.symm ▸ (mem_inter.mp hj).1))
  · rintro ⟨hl, hg⟩
    rw [primary_union]
    intro i hi j hj hij
    obtain ⟨U, hU, hi⟩ := mem_biUnion.mp hi
    obtain ⟨W, hW, hj⟩ := mem_biUnion.mp hj
    by_cases h : U = W
    · subst W
      exact hl U hU hi hj hij
    · exact (hg hU hW h).mono (fun _ hx => mem_biUnion.mpr ⟨i, hi, hx⟩)
        (fun _ hx => mem_biUnion.mpr ⟨j, hj, hx⟩)

variable [Fintype V]

/-- The optional factors available at a fixed primary configuration. -/
def interactions (I : Finset V) (B : Finset X) : Finset V :=
  univ.filter fun v => v ∉ G.pool ∧ Disjoint (G.foot v) B ∧ G.touches v I

@[simp] theorem mem_interactions {v : V} {I : Finset V} {B : Finset X} :
    v ∈ G.interactions I B ↔
      v ∉ G.pool ∧ Disjoint (G.foot v) B ∧ ¬Disjoint (G.foot v) (I.biUnion G.foot) := by
  rw [interactions, mem_filter]
  simp [touches, disjoint_biUnion_right]

/-- Group objects by connected components of their *full* footprints. -/
def dress : CoverGas A X (Finset V) where
  pool := (connectedPlaquettes G.foot).filter G.admissible
  tags := G.marks
  foot := plaquetteSupport G.foot
  weight := fun U => ∏ i ∈ U, G.weight i
  occupied := by
    intro U hU
    obtain ⟨hconn, hadm⟩ := mem_filter.mp hU
    obtain ⟨v⟩ := (mem_filter.mp hconn).2.nonempty
    obtain ⟨i, hi⟩ := G.primary_nonempty hadm ⟨v.1, v.2⟩
    obtain ⟨a, ha⟩ := G.occupied i (mem_inter.mp hi).2
    exact ⟨a, mem_biUnion.mpr ⟨i, hi, ha⟩⟩

private def valid (S : Finset A) (B : Finset X) (U : Finset V) : Prop :=
  G.primary U ∈ G.covers S B ∧ U \ G.pool ⊆ G.interactions (G.primary U) B

private theorem valid_iff (S : Finset A) (B : Finset X) (U : Finset V) :
    G.valid S B U ↔ G.marks U = S ∧ Disjoint (U.biUnion G.foot) B ∧ G.admissible U := by
  rw [valid, mem_covers, disjoint_biUnion_left, disjoint_biUnion_left]
  constructor
  · rintro ⟨⟨_, hm, hd, ht, hf⟩, ho⟩
    refine ⟨hm, ?_, ht, hf, ?_⟩
    · intro v hv
      by_cases h : v ∈ G.pool
      · exact hd v (mem_inter.mpr ⟨hv, h⟩)
      · exact (mem_filter.mp (ho (mem_sdiff.mpr ⟨hv, h⟩))).2.2.1
    · exact fun v hv h => (mem_filter.mp (ho (mem_sdiff.mpr ⟨hv, h⟩))).2.2.2
  · rintro ⟨hm, hd, ht, hf, ho⟩
    refine ⟨⟨inter_subset_right, hm, fun v hv => hd v (mem_inter.mp hv).1, ht, hf⟩, ?_⟩
    intro v hv
    obtain ⟨hv, h⟩ := mem_sdiff.mp hv
    exact mem_filter.mpr ⟨mem_univ _, h, hd v hv, ho v hv h⟩

private theorem mem_dressed_iff [Fintype X] (hne : ∀ i, (G.foot i).Nonempty)
    {S : Finset A} {B : Finset X} {Γ : Finset (Finset V)} :
    Γ ∈ G.dress.covers S B ↔
      IsComponentFamily (plaquetteGraph G.foot) Γ ∧ G.valid S B (Γ.biUnion id) := by
  rw [mem_covers, valid_iff, marks_union, biUnion_biUnion]
  constructor
  · rintro ⟨hc, hm, hd, ht, hf⟩
    have hc' := (isComponentFamily_plaquette_iff G.foot hne Γ).mpr
      ⟨fun _ hU => (mem_filter.mp (hc hU)).1, hf⟩
    have ha : ∀ U ∈ Γ, G.admissible U := fun _ hU => (mem_filter.mp (hc hU)).2
    refine ⟨hc', hm, hd,
      (G.split_disjoint G.tags hc'.2.1).mpr ⟨fun U hU => (ha U hU).1, ht⟩,
      (G.split_disjoint G.foot hc'.2.1).mpr ⟨fun U hU => (ha U hU).2.1, ?_⟩, ?_⟩
    · exact Set.PairwiseDisjoint.mono hf
        (fun _ => biUnion_subset_biUnion_of_subset_left G.foot inter_subset_left)
    · intro v hv h
      obtain ⟨U, hU, hv⟩ := mem_biUnion.mp hv
      obtain ⟨i, hi, hi'⟩ := (ha U hU).2.2 v hv h
      exact ⟨i, G.primary_subset hU hi, hi'⟩
  · rintro ⟨hc, hm, hd, ht, hf, ho⟩
    obtain ⟨hc', hf'⟩ := (isComponentFamily_plaquette_iff G.foot hne Γ).mp hc
    obtain ⟨htl, htg⟩ := (G.split_disjoint G.tags hc.2.1).mp ht
    refine ⟨?_, hm, hd, htg, hf'⟩
    intro U hU
    refine mem_filter.mpr ⟨hc' hU, htl U hU,
      ((G.split_disjoint G.foot hc.2.1).mp hf).1 U hU, ?_⟩
    intro v hv h
    obtain ⟨i, hi, hi'⟩ := ho v (mem_biUnion.mpr ⟨U, hU, hv⟩) h
    obtain ⟨hi, hip⟩ := mem_inter.mp hi
    have hvi : v ≠ i := fun e => h (e.symm ▸ hip)
    exact ⟨i, mem_inter.mpr ⟨hc.mem_of_adj hU hv hi ⟨hvi, hi'⟩, hip⟩, hi'⟩

private theorem separate {S : Finset A} {B : Finset X} {I J : Finset V}
    (hi : I ∈ G.covers S B) (hj : J ⊆ G.interactions I B) :
    G.primary (I ∪ J) = I ∧ (I ∪ J) \ G.pool = J ∧ Disjoint I J := by
  have hp := (G.mem_covers.mp hi).1
  have hq : ∀ v ∈ J, v ∉ G.pool := fun _ hv => (mem_filter.mp (hj hv)).2.1
  refine ⟨?_, ?_, disjoint_left.mpr fun _ h h' => hq _ h' (hp h)⟩
  · ext v
    rw [primary, mem_inter, mem_union]
    exact ⟨fun h => h.1.elim id (fun e => (hq v e h.2).elim),
      fun h => ⟨Or.inl h, hp h⟩⟩
  · ext v
    rw [mem_sdiff, mem_union]
    exact ⟨fun h => h.1.elim (fun e => (h.2 (hp e)).elim) id,
      fun h => ⟨Or.inr h, hq v h⟩⟩

private theorem expand_valid (S : Finset A) (B : Finset X) (F : Finset V → ℝ)
    (w : V → Finset V → ℝ) :
    ∑ I ∈ G.covers S B,
      F I * (∏ i ∈ I, w i I) * ∏ v ∈ G.interactions I B, (1 + w v I) =
    ∑ U ∈ univ.filter (G.valid S B), F (G.primary U) * ∏ v ∈ U, w v (G.primary U) := by
  simp_rw [prod_one_add, mul_sum]
  rw [sum_sigma']
  apply sum_bij (fun p _ => p.1 ∪ p.2)
  · intro p hp
    obtain ⟨hi, hj⟩ := mem_sigma.mp hp
    obtain ⟨hi', hj', -⟩ := G.separate hi (mem_powerset.mp hj)
    exact mem_filter.mpr ⟨mem_univ _, by
      rw [valid, hi', hj']
      exact ⟨hi, mem_powerset.mp hj⟩⟩
  · intro p hp q hq h
    obtain ⟨hi, hj⟩ := mem_sigma.mp hp
    obtain ⟨hi', hj', -⟩ := G.separate hi (mem_powerset.mp hj)
    obtain ⟨hi, hj⟩ := mem_sigma.mp hq
    obtain ⟨hi'', hj'', -⟩ := G.separate hi (mem_powerset.mp hj)
    rw [h] at hi' hj'
    exact Sigma.ext (hi'.symm.trans hi'') (heq_of_eq (hj'.symm.trans hj''))
  · intro U hU
    obtain ⟨hi, hj⟩ := (mem_filter.mp hU).2
    exact ⟨⟨G.primary U, U \ G.pool⟩,
      mem_sigma.mpr ⟨hi, mem_powerset.mpr hj⟩,
      (union_comm _ _).trans (sdiff_union_inter U G.pool)⟩
  · intro p hp
    obtain ⟨hi, hj⟩ := mem_sigma.mp hp
    obtain ⟨hi', -, hd⟩ := G.separate hi (mem_powerset.mp hj)
    rw [hi', prod_union hd, mul_assoc]

omit [DecidableEq V] [Fintype V] in
/-- Primary choices may alter a factor only through intersecting footprints. -/
def LocalChoice (w : V → Finset V → ℝ) : Prop :=
  ∀ v I J, (∀ i, ¬Disjoint (G.foot v) (G.foot i) → (i ∈ I ↔ i ∈ J)) → w v I = w v J

omit [DecidableEq V] [Fintype V] in
/-- The factor may query an arbitrary function of a mask written by
selected objects, provided all reads and writes are covered by footprints. -/
theorem local_of_mask {Y : Type*} [DecidableEq Y] (read write : V → Finset Y)
    (h : ∀ v i, ¬Disjoint (read v) (write i) → ¬Disjoint (G.foot v) (G.foot i))
    (f : V → Finset Y → ℝ) :
    G.LocalChoice (fun v I => f v (read v ∩ I.biUnion write)) := by
  intro v I J he
  refine congrArg (f v) ?_
  ext y
  simp only [mem_inter, mem_biUnion]
  exact ⟨fun ⟨hy, i, hi, hi'⟩ =>
    ⟨hy, i, (he i (h v i (not_disjoint_iff.mpr ⟨y, hy, hi'⟩))).mp hi, hi'⟩,
    fun ⟨hy, i, hi, hi'⟩ =>
    ⟨hy, i, (he i (h v i (not_disjoint_iff.mpr ⟨y, hy, hi'⟩))).mpr hi, hi'⟩⟩

/-- A component can compute its own weights before the other components
are chosen. This includes factors depending jointly on several primaries. -/
theorem sum_dressed_local [Fintype X] (hne : ∀ i, (G.foot i).Nonempty)
    (S : Finset A) (B : Finset X) (F : Finset V → ℝ)
    (w : V → Finset V → ℝ) (hw : G.LocalChoice w) :
    ∑ Γ ∈ G.dress.covers S B,
      F (G.primary (Γ.biUnion id)) * ∏ U ∈ Γ, ∏ v ∈ U, w v (G.primary U) =
    ∑ I ∈ G.covers S B,
      F I * (∏ i ∈ I, w i I) * ∏ v ∈ G.interactions I B, (1 + w v I) := by
  rw [expand_valid]
  apply sum_bij (fun Γ _ => Γ.biUnion id)
  · intro Γ hΓ
    exact mem_filter.mpr ⟨mem_univ _, ((G.mem_dressed_iff hne).mp hΓ).2⟩
  · intro Γ hΓ Δ hΔ he
    exact ((G.mem_dressed_iff hne).mp hΓ).1.eq_of_biUnion_eq
      ((G.mem_dressed_iff hne).mp hΔ).1 he
  · intro U hU
    refine ⟨componentFamily (plaquetteGraph G.foot) U, (G.mem_dressed_iff hne).mpr
      ⟨isComponentFamily_componentFamily _ _, ?_⟩, biUnion_componentFamily _ _⟩
    rw [biUnion_componentFamily]
    exact (mem_filter.mp hU).2
  · intro Γ hΓ
    have hc := ((G.mem_dressed_iff hne).mp hΓ).1
    rw [prod_biUnion hc.2.1]
    refine congrArg (_ * ·) (prod_congr rfl fun U hU => prod_congr rfl fun v hv => ?_)
    apply hw
    intro i hi
    refine ⟨fun h => G.primary_subset hU h, fun h => ?_⟩
    obtain ⟨hi', hip⟩ := mem_inter.mp h
    refine mem_inter.mpr ⟨?_, hip⟩
    by_cases hvi : v = i
    · exact hvi ▸ hv
    · exact hc.mem_of_adj hU hv hi' ⟨hvi, hi⟩

/-- Exact regrouping with obstacles and an unrestricted observable of
the primary objects. No factorization or sign assumption on the observable
or positivity of the activities is needed. -/
theorem sum_dressed [Fintype X] (hne : ∀ i, (G.foot i).Nonempty)
    (S : Finset A) (B : Finset X) (F : Finset V → ℝ) :
    ∑ Γ ∈ G.dress.covers S B,
      F (G.primary (Γ.biUnion id)) * ∏ U ∈ Γ, G.dress.weight U =
    ∑ I ∈ G.covers S B,
      F I * (∏ i ∈ I, G.weight i) * ∏ v ∈ G.interactions I B, (1 + G.weight v) := by
  exact G.sum_dressed_local hne S B F (fun v _ => G.weight v) (fun _ _ _ _ => rfl)

/-- Attach additive exponent corrections as signed optional activities. -/
def correctedWeight (a : V → Finset V → ℝ) (v : V) (I : Finset V) : ℝ :=
  if v ∈ G.pool then G.weight v else Real.exp (a v I) - 1

/-- Exponent corrections can be regrouped on their full read supports.
The vanishing condition concerns only actual covers with nonzero weight.
The unrestricted observable can in particular include a new base density. -/
theorem sum_dressed_correction [Fintype X] (hne : ∀ i, (G.foot i).Nonempty)
    (S : Finset A) (B : Finset X) (F : Finset V → ℝ)
    (a : V → Finset V → ℝ) (ha : G.LocalChoice a)
    (hz : ∀ I ∈ G.covers S B, F I * (∏ i ∈ I, G.weight i) ≠ 0 →
      ∀ v ∉ G.pool, Disjoint (G.foot v) B → ¬G.touches v I → a v I = 0) :
    ∑ Γ ∈ G.dress.covers S B,
      F (G.primary (Γ.biUnion id)) *
        ∏ U ∈ Γ, ∏ v ∈ U, G.correctedWeight a v (G.primary U) =
    ∑ I ∈ G.covers S B,
      F I * (∏ i ∈ I, G.weight i) *
        Real.exp (∑ v : V with v ∉ G.pool ∧ Disjoint (G.foot v) B, a v I) := by
  have hw : G.LocalChoice (G.correctedWeight a) := by
    intro v I J h
    simp only [correctedWeight, ha v I J h]
  rw [G.sum_dressed_local hne S B F _ hw]
  apply sum_congr rfl
  intro I hI
  have he : (∏ i ∈ I, G.correctedWeight a i I) = ∏ i ∈ I, G.weight i :=
    prod_congr rfl fun i hi => ite_eq_left ((G.mem_covers.mp hI).1 hi)
  rw [he]
  by_cases hn : F I * (∏ i ∈ I, G.weight i) = 0
  · rw [hn, zero_mul, zero_mul]
  refine congrArg (F I * (∏ i ∈ I, G.weight i) * ·) ?_
  have hsum : (∑ v ∈ G.interactions I B, a v I) =
      ∑ v : V with v ∉ G.pool ∧ Disjoint (G.foot v) B, a v I := by
    apply sum_subset
    · intro v hv
      obtain ⟨-, h, hd, -⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_univ _, h, hd⟩
    · intro v hv h
      obtain ⟨hu, hp, hd⟩ := mem_filter.mp hv
      exact hz I hI hn v hp hd (fun ht => h (mem_filter.mpr ⟨hu, hp, hd, ht⟩))
  rw [← hsum, Real.exp_sum]
  apply prod_congr rfl
  intro v hv
  rw [correctedWeight, ite_eq_right (G.mem_interactions.mp hv).1]
  ring

end Mettapedia.Combinatorics.PolymerGas.CoverGas

namespace Mettapedia.Combinatorics.PolymerGas

variable {V X : Type*}

/-- Charge every item to a hit. Different hits of one item are allowed
and items without a hit must be excluded in advance. -/
theorem sum_le_of_hits {I J : Type*} (s : Finset I) (t : Finset J)
    (r : I → J → Prop) [∀ i j, Decidable (r i j)]
    {f : I → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, ∃ j ∈ t, r i j) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ t, ∑ i ∈ s with r i j, f i := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  obtain ⟨j, hj, hr⟩ := h i hi
  calc
    _ = if r i j then f i else 0 := by simp [hr]
    _ ≤ _ := single_le_sum (f := fun k => if r i k then f i else 0)
      (fun _ _ => by split <;> simp [hf i hi]) hj

variable [Fintype V] [DecidableEq V] (supp : V → Finset X)

omit [Fintype V] [DecidableEq V] in
private theorem connected_singleton (i : V) :
    ((plaquetteGraph supp).induce (({i} : Finset V) : Set V)).Connected := by
  rw [coe_singleton]
  exact SimpleGraph.Connected.of_subsingleton

/-- Site estimates imply the graph criterion even for arbitrarily large
footprints with unbounded degrees. -/
theorem neighbor_le_of_hits {w a : V → ℝ} {δ : ℝ} (hw : ∀ v, 0 ≤ w v)
    (hit : ∀ x, ∑ i : V with x ∈ supp i, w i * Real.exp (a i) ≤ δ)
    (hsize : ∀ i, (supp i).card * δ ≤ a i) (i : V) :
    ∑ j ∈ (plaquetteGraph supp).neighborFinset i, w j * Real.exp (a j) ≤ a i := by
  have hn : ∀ j, 0 ≤ w j * Real.exp (a j) :=
    fun j => mul_nonneg (hw _) (Real.exp_pos _).le
  apply (sum_le_of_hits _ (supp i) (fun j x => x ∈ supp j)
    (fun j _ => hn j) ?_).trans
  · apply le_trans (b := ∑ _x ∈ supp i, δ)
    · apply sum_le_sum
      intro x _
      exact le_trans (sum_le_sum_of_subset_of_nonneg
        (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
        (fun j _ _ => hn j)) (hit x)
    · simpa only [sum_const, nsmul_eq_mul] using hsize i
  · intro j hj
    exact not_disjoint_iff.mp (((plaquetteGraph supp).mem_neighborFinset i j).mp hj).2

/-- The non-singleton part of an arbitrary family of connected selections.
The factor c can include a reward for each mandatory type that occurs.
The subtraction of one keeps the full smallness of the second factor. -/
theorem connected_remainder {w a : V → ℝ} {c : ℝ} {H : Finset (Finset V)}
    {price : Finset V → ℝ} (hc : 0 ≤ c) (hw : ∀ v, 0 ≤ w v)
    (ha : ∀ i, ∑ j ∈ (plaquetteGraph supp).neighborFinset i, w j * Real.exp (a j) ≤ a i)
    (hH : H ⊆ connectedPlaquettes supp)
    (hp : ∀ U ∈ H, 1 < U.card → c * |price U| ≤ ∏ i ∈ U, w i) (T : Finset V)
    (r : Finset V → Prop) [DecidablePred r] (hr : ∀ U ∈ H, r U → ∃ i ∈ T, i ∈ U) :
    c * (∑ U ∈ H with r U ∧ 1 < U.card, |price U|) ≤
      ∑ i ∈ T, w i * (Real.exp (a i) - 1) := by
  rw [mul_sum]
  apply (sum_le_of_hits _ T (fun U i => i ∈ U)
    (fun U _ => mul_nonneg hc (abs_nonneg (price U))) ?_).trans
  · apply sum_le_sum
    intro i _
    let R := rootedFamily (plaquetteGraph supp) univ i
    have hi : {i} ∈ R := (mem_rootedFamily _).mpr
      ⟨subset_univ _, mem_singleton_self _, connected_singleton supp i⟩
    calc
      _ ≤ ∑ U ∈ R.erase {i}, ∏ j ∈ U, w j := by
        refine (sum_le_sum (fun U hU =>
          hp U (mem_filter.mp (mem_filter.mp hU).1).1
            (mem_filter.mp (mem_filter.mp hU).1).2.2)).trans ?_
        apply sum_le_sum_of_subset_of_nonneg
        · intro U hU
          obtain ⟨hU, hui⟩ := mem_filter.mp hU
          obtain ⟨hU, -, hn⟩ := mem_filter.mp hU
          refine mem_erase.mpr ⟨?_, (mem_rootedFamily _).mpr
            ⟨subset_univ _, hui, (mem_filter.mp (hH hU)).2⟩⟩
          rintro rfl
          simp at hn
        · exact fun _ _ _ => prod_nonneg (fun _ _ => hw _)
      _ ≤ _ := by
        have h := connectedWeight_le_of_neighbor_sum (plaquetteGraph supp) hw ha univ i
        change (∑ U ∈ R, ∏ j ∈ U, w j) ≤ _ at h
        rw [← sum_erase_add _ _ hi, prod_singleton] at h
        linarith
  · intro U hU
    exact hr U (mem_filter.mp hU).1 (mem_filter.mp hU).2.1

/-- At a prescribed site, charge each hit to a constituent. -/
theorem connected_hit_remainder {w a : V → ℝ} {c : ℝ} {H : Finset (Finset V)}
    {price : Finset V → ℝ} (hc : 0 ≤ c) (hw : ∀ v, 0 ≤ w v)
    (ha : ∀ i, ∑ j ∈ (plaquetteGraph supp).neighborFinset i, w j * Real.exp (a j) ≤ a i)
    (hH : H ⊆ connectedPlaquettes supp)
    (hp : ∀ U ∈ H, 1 < U.card → c * |price U| ≤ ∏ i ∈ U, w i) (x : X) :
    c * (∑ U ∈ H with x ∈ U.biUnion supp ∧ 1 < U.card, |price U|) ≤
      ∑ i : V with x ∈ supp i, w i * (Real.exp (a i) - 1) := by
  apply connected_remainder supp hc hw ha hH hp
  intro U _ hU
  obtain ⟨i, hi, hix⟩ := mem_biUnion.mp hU
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, hix⟩, hi⟩

private theorem exp_sub_le_scaled {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x : ℝ) :
    Real.exp (t * x) - 1 ≤ t * Real.exp x := by
  have h₀ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(t*x))) (Real.exp_pos (t*x)).le
  have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-t*x)) (Real.exp_pos (t*x)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h₀
  rw [← Real.exp_add, sub_add_cancel] at h₁
  linarith [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left h₁ ht]

/-- A small total budget per site makes the cost of all attachments
small relative to the selected roots alone. Root positions can be much
sparser than the footprints used for the site estimate. -/
theorem connected_remainder_small {w a : V → ℝ} {c : ℝ} {H : Finset (Finset V)}
    {price : Finset V → ℝ} (hc : 0 ≤ c) (hw : ∀ v, 0 ≤ w v)
    {ε σ : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) (hs : 0 ≤ σ)
    (hit : ∀ x, ∑ i : V with x ∈ supp i, w i * Real.exp (a i) ≤ ε * σ)
    (hsize : ∀ i, (supp i).card * σ ≤ a i)
    (hH : H ⊆ connectedPlaquettes supp)
    (hp : ∀ U ∈ H, 1 < U.card → c * |price U| ≤ ∏ i ∈ U, w i) (T : Finset V)
    (r : Finset V → Prop) [DecidablePred r] (hr : ∀ U ∈ H, r U → ∃ i ∈ T, i ∈ U) :
    c * (∑ U ∈ H with r U ∧ 1 < U.card, |price U|) ≤
      ε * ∑ i ∈ T, w i * Real.exp (a i) := by
  have hn := neighbor_le_of_hits supp hw (a := fun i => ε * a i) (δ := ε * σ)
    (fun x => le_trans (sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_of_le_one_left
        ((mul_nonneg (Nat.cast_nonneg _) hs).trans (hsize i)) he')) (hw i))) (hit x))
    (fun i => by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hsize i) he)
  apply (connected_remainder supp hc hw hn hH hp T r hr).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (exp_sub_le_scaled he he' _) (hw i)

namespace CoverGas

variable {A : Type*} (G : CoverGas A X V)

@[simp] theorem singleton_mem_dress {i : V} : {i} ∈ G.dress.pool ↔ i ∈ G.pool := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := G.primary_nonempty (mem_filter.mp h).2 (singleton_nonempty i)
    obtain ⟨hji, hj⟩ := mem_inter.mp hj
    exact mem_singleton.mp hji ▸ hj
  · intro hi
    have he : G.primary {i} = {i} := inter_eq_left.mpr (singleton_subset_iff.mpr hi)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, connected_singleton _ i⟩, ?_⟩
    rw [admissible, he]
    simp [hi]

/-- At each site the singleton contribution is exactly the original
hit sum, including its signs. -/
theorem sum_dressed_singletons (x : X) (F : Finset V → ℝ) :
    ∑ U ∈ G.dress.pool with x ∈ G.dress.foot U ∧ U.card = 1, F U =
      ∑ i ∈ G.pool with x ∈ G.foot i, F {i} := by
  symm
  apply sum_bij (fun i _ => {i})
  · intro i hi
    obtain ⟨hi, hx⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨G.singleton_mem_dress.mpr hi,
      by simpa [dress, plaquetteSupport] using hx, card_singleton _⟩
  · exact fun _ _ _ _ h => singleton_injective h
  · intro U hU
    obtain ⟨hu, hx, hc⟩ := mem_filter.mp hU
    obtain ⟨i, rfl⟩ := card_eq_one.mp hc
    exact ⟨i, mem_filter.mpr ⟨G.singleton_mem_dress.mp hu,
      by simpa [dress, plaquetteSupport] using hx⟩, rfl⟩
  · exact fun _ _ => rfl

/-- Site bound for the new gas. Arbitrary geometric and differentiation
costs can be included in the price. Only the multi-object prices need
product envelopes. -/
theorem dress_hit_le {w a : V → ℝ} {c δ : ℝ} {price : Finset V → ℝ}
    (hc : 0 ≤ c) (hw : ∀ i, 0 ≤ w i)
    (hit : ∀ x, ∑ i : V with x ∈ G.foot i, w i * Real.exp (a i) ≤ δ)
    (hsize : ∀ i, (G.foot i).card * δ ≤ a i)
    (hp : ∀ U ∈ G.dress.pool, 1 < U.card → c * |price U| ≤ ∏ i ∈ U, w i) (x : X) :
    c * ((∑ U ∈ G.dress.pool with x ∈ G.dress.foot U, |price U|) -
      ∑ i ∈ G.pool with x ∈ G.foot i, |price {i}|) ≤
      ∑ i : V with x ∈ G.foot i, w i * (Real.exp (a i) - 1) := by
  rw [← G.sum_dressed_singletons x (fun U => |price U|)]
  have he : (∑ U ∈ G.dress.pool with x ∈ G.dress.foot U, |price U|) =
      (∑ U ∈ G.dress.pool with x ∈ G.dress.foot U ∧ 1 < U.card, |price U|) +
      ∑ U ∈ G.dress.pool with x ∈ G.dress.foot U ∧ U.card = 1, |price U| := by
    simp_rw [sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro U _
    by_cases h : x ∈ G.dress.foot U
    · obtain ⟨i, hi, -⟩ := mem_biUnion.mp h
      have hh := card_pos.mpr (show U.Nonempty from ⟨i, hi⟩)
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hh) with he|hl
      · simp [h, ← he]
      · simp [h, hl, hl.ne']
    · simp [h]
  rw [he, add_sub_cancel_right]
  exact connected_hit_remainder G.foot hc hw (neighbor_le_of_hits G.foot hw hit hsize)
    (fun _ hU => (mem_filter.mp hU).1) hp x

end CoverGas

end Mettapedia.Combinatorics.PolymerGas
