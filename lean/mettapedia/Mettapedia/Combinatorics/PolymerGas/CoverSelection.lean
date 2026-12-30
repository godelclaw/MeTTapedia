import Mettapedia.Combinatorics.PolymerGas.CoverInteraction

/-!
# Connected expansion with local choices and prescribed flags

A selected object may change the formulas of nearby objects, including
their eligibility tests. The footprints include these queries as well
as all noise coordinates. The original exclusion tests are factors of
the integrand. Intersections of enlarged footprints join factors in
one integral, even when both were eligible in the original selection.

Connected components writing a flag form a cover gas. The remaining
components form the ordinary gas outside this cover. The reindexing
works over a commutative semiring, including polynomial marks.
-/

open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas.Selection

variable {V X A : Type*} [Fintype V] [DecidableEq V] [Fintype X]
    {R : Type}
    (read : V → Finset X) (write : V → Finset A)

/-- A component is forced precisely when it contains a flag writer. -/
def forced (w : Finset V → R) : CoverGas A X (Finset V) R where
  pool := (connectedPlaquettes read).filter fun C => (C.biUnion write).Nonempty
  tags C := C.biUnion write
  foot := plaquetteSupport read
  weight := w
  occupied _ h := (mem_filter.mp h).2

def ordinary (B : Finset X) :=
  (connectedPlaquettes read).filter fun C =>
    C.biUnion write = ∅ ∧ Disjoint (plaquetteSupport read C) B

variable {read write} {site : A → X}
    (hw : ∀ i, ∀ e ∈ write i, site e ∈ read i)
    (hne : ∀ i, (read i).Nonempty)

include hw in
omit [Fintype X] [Fintype V] [DecidableEq V] in
theorem location {C : Finset V} {e : A} (h : e ∈ C.biUnion write) :
    site e ∈ plaquetteSupport read C := by
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨i,hi,hw i e he⟩

include hw in
omit [Fintype X] [Fintype V] in
/-- Global coverage enforces the full local test, including the absence
of unwritten flags in the part of a footprint added for a query. -/
theorem exact_local {Γ : Finset (Finset V)}
    (hd : (Γ : Set (Finset V)).PairwiseDisjoint (plaquetteSupport read))
    {S : Finset A} (hS : (Γ.biUnion id).biUnion write = S)
    {C : Finset V} (hC : C ∈ Γ) :
    C.biUnion write = S.filter fun e => site e ∈ plaquetteSupport read C := by
  subst S
  ext e
  rw [mem_filter]
  constructor
  · intro h
    exact ⟨biUnion_subset_biUnion_of_subset_left write
      (show C ⊆ Γ.biUnion id from fun _ hi => mem_biUnion.mpr ⟨C,hC,hi⟩) h,
      location hw h⟩
  · rintro ⟨he,h⟩
    rw [biUnion_biUnion] at he
    obtain ⟨D,hD,he⟩ := mem_biUnion.mp he
    by_cases hcd : C = D
    · exact hcd.symm ▸ he
    exact (disjoint_left.mp (hd hC hD hcd) h (location hw he)).elim

variable (read write)

def selections (S : Finset A) (B : Finset X) :=
  univ.filter fun U : Finset V => U.biUnion write = S ∧ Disjoint (U.biUnion read) B

private def pairs (w : Finset V → R) (S : Finset A) (B : Finset X) :=
  ((forced read write w).covers S B).sigma fun I =>
    (ordinary read write (B ∪ I.biUnion (plaquetteSupport read))).powerset.filter
      (IsCompatible (plaquetteGraph (plaquetteSupport read)))

variable {read write} {w : Finset V → R} {S : Finset A} {B : Finset X}
    {I J : Finset (Finset V)}

omit [Fintype X] in
private theorem mem_pairs :
    (⟨I,J⟩ : (_ : Finset (Finset V)) × Finset (Finset V)) ∈ pairs read write w S B ↔
      I ∈ (forced read write w).covers S B ∧
      J ⊆ ordinary read write (B ∪ I.biUnion (plaquetteSupport read)) ∧
      (J : Set (Finset V)).PairwiseDisjoint (plaquetteSupport read) := by
  simp only [pairs, mem_sigma, mem_filter, mem_powerset, isCompatible_plaquetteGraph_iff]

omit [Fintype X] in
private theorem separate (h : ⟨I,J⟩ ∈ pairs read write w S B) :
    (I ∪ J).filter (fun C => (C.biUnion write).Nonempty) = I ∧
    (I ∪ J).filter (fun C => ¬(C.biUnion write).Nonempty) = J ∧ Disjoint I J := by
  obtain ⟨hi,hj,-⟩ := mem_pairs.mp h
  have hp := ((forced read write w).mem_covers.mp hi).1
  have hI : ∀ C ∈ I, (C.biUnion write).Nonempty := fun _ hc => (mem_filter.mp (hp hc)).2
  have hJ : ∀ C ∈ J, ¬(C.biUnion write).Nonempty := fun C hc hne =>
    hne.ne_empty (mem_filter.mp (hj hc)).2.1
  exact ⟨by ext C; rw [mem_filter, mem_union]; grind,
    by ext C; rw [mem_filter, mem_union]; grind,
    disjoint_left.mpr fun _ hc hd => hJ _ hd (hI _ hc)⟩

omit [Fintype X] [Fintype V] in
private theorem join_tags {U W : Finset (Finset V)}
    (hw : ∀ C ∈ W, ¬(C.biUnion write).Nonempty) :
    ((U ∪ W).biUnion id).biUnion write = U.biUnion (fun C => C.biUnion write) := by
  rw [biUnion_biUnion]
  ext e
  simp only [mem_biUnion, mem_union, id_eq]
  constructor
  · rintro ⟨C,h,i,hi,he⟩
    exact ⟨C,h.resolve_right (fun hc => hw C hc ⟨e,mem_biUnion.mpr ⟨i,hi,he⟩⟩),i,hi,he⟩
  · rintro ⟨C,h,i,hi,he⟩
    exact ⟨C,Or.inl h,i,hi,he⟩

include hne in
private theorem join (h : ⟨I,J⟩ ∈ pairs read write w S B) :
    IsComponentFamily (plaquetteGraph read) (I ∪ J) ∧
    (I ∪ J).biUnion id ∈ selections read write S B := by
  obtain ⟨hi,hj,hd⟩ := mem_pairs.mp h
  obtain ⟨hp,hs,hb,-,hf⟩ := (forced read write w).mem_covers.mp hi
  have hJ : ∀ C ∈ J, ¬(C.biUnion write).Nonempty :=
    fun C hc hn => hn.ne_empty (mem_filter.mp (hj hc)).2.1
  have hD (C) (hC : C ∈ J) := disjoint_union_right.mp (mem_filter.mp (hj hC)).2.2
  constructor
  · apply (isComponentFamily_plaquette_iff read hne _).mpr
    rw [coe_union, Set.pairwiseDisjoint_union]
    refine ⟨union_subset (fun c h => (mem_filter.mp (hp h)).1)
      (fun c h => (mem_filter.mp (hj h)).1), hf, hd, ?_⟩
    intro C hc D hd _
    exact ((disjoint_biUnion_right ..).mp (hD D hd).2 C hc).symm
  · refine mem_filter.mpr ⟨mem_univ _, (join_tags hJ).trans hs, ?_⟩
    rw [biUnion_biUnion, union_biUnion, disjoint_union_left]
    exact ⟨hb, (disjoint_biUnion_left ..).mpr fun C hc => (hD C hc).1⟩

include hw hne in
private theorem split {Γ : Finset (Finset V)}
    (hg : IsComponentFamily (plaquetteGraph read) Γ)
    (hu : Γ.biUnion id ∈ selections read write S B) :
    ⟨Γ.filter fun C => (C.biUnion write).Nonempty,
      Γ.filter fun C => ¬(C.biUnion write).Nonempty⟩ ∈ pairs read write w S B := by
  rw [mem_pairs, CoverGas.mem_covers]
  let I := Γ.filter fun C => (C.biUnion write).Nonempty
  let J := Γ.filter fun C => ¬(C.biUnion write).Nonempty
  have hi : I ⊆ Γ := filter_subset ..
  have hj : J ⊆ Γ := filter_subset ..
  have he : I ∪ J = Γ := by ext; simp only [I,J,mem_filter,mem_union]; tauto
  have hn : ∀ C ∈ J, ¬(C.biUnion write).Nonempty := fun _ hc => (mem_filter.mp hc).2
  obtain ⟨hc,hd⟩ := (isComponentFamily_plaquette_iff read hne Γ).mp hg
  obtain ⟨hs,hb⟩ := (mem_filter.mp hu).2
  rw [biUnion_biUnion, disjoint_biUnion_left] at hb
  have htag : I.biUnion (fun C => C.biUnion write) = S := by
    rw [← join_tags hn, he, hs]
  refine ⟨⟨fun C h => mem_filter.mpr ⟨hc (hi h), (mem_filter.mp h).2⟩, htag,
    (disjoint_biUnion_left ..).mpr fun C h => hb C (hi h), ?_, fun _ a _ b => hd (hi a) (hi b)⟩,
    ?_, fun _ a _ b => hd (hj a) (hj b)⟩
  · intro C hC D hD hne
    exact disjoint_left.mpr fun _ he hf =>
      disjoint_left.mp (hd (hi hC) (hi hD) hne) (location hw he) (location hw hf)
  · intro C hC
    refine mem_filter.mpr ⟨hc (hj hC), not_nonempty_iff_eq_empty.mp (hn C hC),
      disjoint_union_right.mpr ⟨hb C (hj hC), (disjoint_biUnion_right ..).mpr ?_⟩⟩
    intro D hD
    exact hd (hj hC) (hi hD) (fun e => hn C hC (e.symm ▸ (mem_filter.mp hD).2))

variable [CommSemiring R]

/-- At fixed flags and obstacle, integrate each connected component once,
then sum the ordinary gas outside the selected forced components. -/
def expansion (read : V → Finset X) (write : V → Finset A) (w : Finset V → R)
    (S : Finset A) (B : Finset X) :=
  ∑ I ∈ (forced read write w).covers S B, (∏ C ∈ I, w C) *
    partitionFunction (plaquetteGraph (plaquetteSupport read)) w
      (ordinary read write (B ∪ I.biUnion (plaquetteSupport read)))

include hw hne in
private theorem reindex (F : Finset V → R)
    (hf : ∀ Γ, IsComponentFamily (plaquetteGraph read) Γ →
      F (Γ.biUnion id) = ∏ C ∈ Γ, w C) :
    expansion read write w S B = ∑ U ∈ selections read write S B, F U := by
  unfold expansion partitionFunction
  simp_rw [← sum_filter, mul_sum]
  rw [sum_sigma']
  apply sum_bij (fun p _ => (p.1 ∪ p.2).biUnion id)
  · rintro ⟨I,J⟩ h
    exact (join hne (w := w) h).2
  · rintro ⟨I,J⟩ h ⟨I',J'⟩ h' e
    change ⟨I,J⟩ ∈ pairs read write w S B at h
    change ⟨I',J'⟩ ∈ pairs read write w S B at h'
    have hc := (join hne h).1.eq_of_biUnion_eq (join hne h').1 e
    obtain ⟨a,b,-⟩ := separate h
    obtain ⟨a',b',-⟩ := separate h'
    rw [hc] at a b
    exact Sigma.ext (a.symm.trans a') (heq_of_eq (b.symm.trans b'))
  · intro U hU
    let Γ := componentFamily (plaquetteGraph read) U
    have hu : Γ.biUnion id = U := biUnion_componentFamily _ _
    have hg : IsComponentFamily (plaquetteGraph read) Γ := isComponentFamily_componentFamily _ _
    refine ⟨_, split (w := w) hw hne hg (hu.symm ▸ hU), ?_⟩
    have he : Γ.filter (fun C => (C.biUnion write).Nonempty) ∪
        Γ.filter (fun C => ¬(C.biUnion write).Nonempty) = Γ := by
      ext; simp only [mem_filter, mem_union]; tauto
    exact (congrArg (fun T => T.biUnion id) he).trans hu
  · rintro ⟨I,J⟩ h
    change ⟨I,J⟩ ∈ pairs read write w S B at h
    exact ((hf _ (join hne h).1).trans (prod_union (separate h).2.2)).symm

omit [Fintype X] [Fintype V] [DecidableEq V] in
/-- A factor at a selected object sees the selection on intersecting
footprints only. The view may include absences and multiple writers. -/
def Local {D : Type*} (read : V → Finset X) (u : V → Finset V → D) :=
  ∀ i I J, i ∈ I → i ∈ J →
    (∀ v, ¬Disjoint (read i) (read v) → (v ∈ I ↔ v ∈ J)) → u i I = u i J

omit [Fintype X] [Fintype V] in
theorem factor {u : V → Finset V → R} (h : Local read u)
    {Γ : Finset (Finset V)} (hg : IsComponentFamily (plaquetteGraph read) Γ) :
    (∏ i ∈ Γ.biUnion id, u i (Γ.biUnion id)) = ∏ C ∈ Γ, ∏ i ∈ C, u i C := by
  rw [prod_biUnion hg.2.1]
  apply prod_congr rfl
  intro C hc
  apply prod_congr rfl
  intro i hi
  have sub : C ⊆ Γ.biUnion id := fun _ h => mem_biUnion.mpr ⟨C,hc,h⟩
  apply h _ _ _ (sub hi) hi
  intro v hv
  refine ⟨fun h => ?_, fun h => sub h⟩
  by_cases e : i = v
  · exact e ▸ hi
  exact hg.mem_of_adj hc hi h ⟨e,hv⟩

include hw hne in
theorem sum {u : V → Finset V → R} (h : Local read u) (S : Finset A) (B : Finset X) :
    (∑ U ∈ selections read write S B, ∏ i ∈ U, u i U) =
      expansion read write (fun C => ∏ i ∈ C, u i C) S B :=
  (reindex hw hne _ (fun _ hg => factor h hg)).symm

omit [Fintype X] [Fintype V] [DecidableEq V] in
theorem Local.enlarge {D : Type*} {u : V → Finset V → D} (h : Local read u)
    {r : V → Finset X} (hr : ∀ i, read i ⊆ r i) : Local r u := by
  intro i I J hi hj he
  exact h i I J hi hj (fun v hv => he v fun hd => hv (hd.mono (hr i) (hr v)))

include hw hne in
/-- Enlarging the reads in the component decomposition leaves the sum
unchanged when the original factors, including conflicts, are kept. -/
theorem regroup {u : V → Finset V → R} (h : Local read u)
    {r : V → Finset X} (hr : ∀ i, read i ⊆ r i) (S : Finset A) :
    expansion read write (fun C => ∏ i ∈ C, u i C) S ∅ =
    expansion r write (fun C => ∏ i ∈ C, u i C) S ∅ := by
  rw [← sum hw hne h,
      ← sum (write := write) (site := site) (fun i e he => hr i (hw i e he))
        (fun i => (hne i).mono (hr i)) (h.enlarge hr)]
  simp [selections]

variable {E : Type*} [MeasurableSpace E] {𝕜 : Type} [RCLike 𝕜]
    (ν : Measure E) [IsProbabilityMeasure ν] (base : E)
    {u : V → Finset V → (X → E) → 𝕜}

include hw hne base in
/-- The selected factors in a component share one configuration. Only
distinct components are integrated independently. The formula allows
both hard measurable tests and signed or complex weights. -/
theorem integrate (h : Local read u)
    (hm : ∀ i U, Measurable (u i U))
    (hr : ∀ i U, i ∈ U → ∀ x y, (∀ a ∈ read i, x a = y a) → u i U x = u i U y)
    (hi : ∀ U, Integrable (fun x => ∏ i ∈ U, u i U x) (Measure.pi fun _ : X => ν))
    (S : Finset A) (B : Finset X) :
    (∫ x, ∑ U ∈ selections read write S B, ∏ i ∈ U, u i U x ∂Measure.pi (fun _ : X => ν)) =
      expansion read write
        (fun C => ∫ x, ∏ i ∈ C, u i C x ∂Measure.pi (fun _ : X => ν)) S B := by
  rw [integral_finsetSum _ (fun U _ => hi U)]
  symm
  apply reindex hw hne
  intro Γ hg
  have he (x : X → E) := factor (u := fun i U => u i U x)
    (fun i I J hi hj hh => congrFun (h i I J hi hj hh) x) hg
  simp_rw [he]
  apply integral_prod_of_disjoint_supports ν base (plaquetteSupport read)
    (fun C x => ∏ i ∈ C, u i C x)
  · exact fun C => Finset.measurable_prod _ fun i _ => hm i C
  · intro C x y hxy
    exact prod_congr rfl fun i hi => hr i C hi x y
      (fun a ha => hxy a (mem_biUnion.mpr ⟨i,hi,ha⟩))
  · exact ((isComponentFamily_plaquette_iff read hne _).mp hg).2

end Mettapedia.Combinatorics.PolymerGas.Selection
