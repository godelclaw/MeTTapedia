import Mettapedia.Combinatorics.WitnessRigidity.AccessShatter

/-!
# Extension weights and scarce resources

A threshold on Goertzel weakness propagates to all affordable blocks.
For counting it matters how many disjoint extension sets can pass the
threshold. A price on labels certifies an upper bound on this packing
number even when extension sets have very different sizes.
-/

open Finset Mettapedia.Algebra.QuantaleWeakness
namespace Mettapedia.Combinatorics.WitnessRigidity.Access

variable {X I C H Y K Q : Type*} [Field K] [Fintype I] [Fintype H] [DecidableEq Y]
  [Monoid Q] [CompleteLattice Q]
  {V : Set (X → K)} {target : I → X → Y} {c : X → C} {read : I → C → H → Y}
  {S : Set X} {A : X → Finset H} {n a b r w : ℕ}

noncomputable def score (wf : WeightFunction H Q) (B : Finset H) : Q :=
  weakness wf (inducedPairEvent B)

theorem score_mono (wf : WeightFunction H Q) {B D : Finset H} (sub : B ⊆ D) :
    score wf B ≤ score wf D :=
  weakness_mono wf _ _ (product_subset_product sub sub)

theorem score_uniform (q : Q) {B : Finset H} (h : B.Nonempty) :
    score ⟨fun _ => q⟩ B = q*q := by
  obtain ⟨i,hi⟩ := h
  refine le_antisymm (sSup_le ?_) (le_sSup ?_)
  · rintro _ ⟨p,_,rfl⟩
    exact le_rfl
  exact ⟨(i,i),mem_product.mpr ⟨hi,hi⟩,rfl⟩

theorem Costs.score (p : Costs V target c read a b) (full : Complete V n S)
    (wf : WeightFunction H Q) {q : Q}
    (ok : ∀ x ∈ S, q ≤ score wf (choices target c read univ x))
    (T : Finset I) (price : #T * (a+b) ≤ n) (x : X) :
    q ≤ score wf (choices target c read T x) := by
  obtain ⟨y,hy,e⟩ := p.copy full T price x
  rw [e]
  apply (ok y hy).trans
  refine score_mono _ (fun h hh => mem_filter.mpr ⟨mem_univ _,fun i _ => ?_⟩)
  exact (mem_filter.mp hh).2 i (mem_univ _)

theorem Packs.price (p : Packs S A r) (u : H → ℕ)
    (ok : ∀ x ∈ S, w ≤ ∑ h ∈ A x, u h) :
    r*w ≤ ∑ h, u h := by
  classical
  obtain ⟨x,yes,dis⟩ := p
  let B i := A (x i)
  have pd : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint B :=
    fun _ _ _ _ ne => dis ne
  calc
    _ = ∑ _i : Fin r, w := by simp
    _ ≤ ∑ i, ∑ h ∈ B i, u h := sum_le_sum fun i _ => ok _ (yes i)
    _ = ∑ h ∈ univ.biUnion B, u h := (sum_biUnion pd).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem Packs.abundant (p : Packs S A r) (ok : ∀ x ∈ S, w ≤ bennettWeakness (A x)) :
    r*w ≤ Fintype.card H := by
  simpa using p.price (w := w) (fun _ => 1) (by simpa [bennettWeakness] using ok)

theorem Packs.threshold (p : Packs S A r) (wf : WeightFunction H Q) {q : Q}
    (ok : ∀ x ∈ S, q ≤ score wf (A x))
    (u : H → ℕ) (bound : ∀ B, q ≤ score wf B → w ≤ ∑ h ∈ B, u h) :
    r*w ≤ ∑ h, u h := p.price u (fun x hx => bound _ (ok x hx))

theorem Packs.scarce [DecidableEq H] (p : Packs S A r) (wf : WeightFunction H Q) {q : Q}
    (ok : ∀ x ∈ S, q ≤ score wf (A x))
    (R : Finset H) (rare : ¬ q ≤ score wf (univ \ R)) :
    r ≤ #R := by
  have t := p.threshold wf ok (fun h => if h ∈ R then 1 else 0) (w := 1) (by
    intro B good
    have meet : (B ∩ R).Nonempty := by
      by_contra no
      exact rare (good.trans (score_mono _ (fun i hi =>
        mem_sdiff.mpr ⟨mem_univ _,fun hj => no ⟨_,mem_inter.mpr ⟨hi,hj⟩⟩⟩)))
    simpa [← sum_filter,filter_mem_eq_inter] using card_pos.mpr meet)
  simpa [← sum_filter] using t

end Mettapedia.Combinatorics.WitnessRigidity.Access
