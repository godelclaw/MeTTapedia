import Mettapedia.Combinatorics.WitnessRigidity.CutRank

/-!
# When extension classes give the exact rank

A family is represented by an arbitrary list of witnesses.
A statistic on witnesses is complete at a cut if combining the
left side of one witness with the right side of another is valid
exactly when the statistics agree. The statistic may have any type
and the representation may have repetitions.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι W J I K : Type*} [DecidableEq ι] [DecidableEq W] [Fintype J] [Field K]
  {Z : Finset I} {U V : Finset ι} {encode : I → Finset ι} {key : I → W}

def splice (U V x y : Finset ι) := (x ∩ U) ∪ (y ∩ V)

structure BlockKey (Z : Finset I) (encode : I → Finset ι) (U V : Finset ι)
    (key : I → W) : Prop where
  disjoint : Disjoint U V
  complete : ∀ a ∈ Z, ∀ b ∈ Z,
    splice U V (encode a) (encode b) ∈ Z.image encode ↔ key a = key b

theorem splice_cut (h : Disjoint U V) {x y : Finset ι} (hx : x ⊆ U) (hy : y ⊆ V) :
    (x ∪ y) ∩ U = x ∧ (x ∪ y) ∩ V = y := by
  simp [union_inter_distrib_right,inter_eq_left.mpr hx,inter_eq_left.mpr hy,
    disjoint_iff_inter_eq_empty.mp (h.mono_left hx),
    disjoint_iff_inter_eq_empty.mp (h.symm.mono_left hy)]

theorem BlockKey.lower (b : BlockKey Z encode U V key)
    (h : FactorsAcross J U V (truth K (Z.image encode))) :
    (Z.image key).card ≤ Fintype.card J := by
  have hw (j : ↥(Z.image key)) : ∃ a ∈ Z, key a = j.val := mem_image.mp j.property
  choose r hr he using hw
  have hc := h.identity (fun j => encode (r j) ∩ U) (fun j => encode (r j) ∩ V)
    (fun _ => inter_subset_right) (fun _ => inter_subset_right)
    (fun i j => by
      change splice U V _ _ ∈ Z.image encode ↔ _
      rw [b.complete _ (hr i) _ (hr j),he,he,Subtype.val_inj])
  simpa using hc

def appears (Z : Finset I) (encode : I → Finset ι) (key : I → W)
    (U : Finset ι) (j : W) (x : Finset ι) : Prop :=
  ∃ a ∈ Z, key a = j ∧ encode a ∩ U = x

omit [DecidableEq W] in
theorem BlockKey.join (b : BlockKey Z encode U V key) {i j : W} {x y : Finset ι}
    (hx : appears Z encode key U i x) (hy : appears Z encode key V j y) :
    x ∪ y ∈ Z.image encode ↔ i = j := by
  obtain ⟨a,ha,rfl,rfl⟩ := hx
  obtain ⟨c,hc,rfl,rfl⟩ := hy
  exact b.complete _ ha _ hc

theorem FactorsAcross.enlarge {L : Type*} [Fintype L] {R : Type*} [CommSemiring R]
    {f : Finset ι → R} (h : FactorsAcross L U V f) (hle : Fintype.card L ≤ Fintype.card J) :
    FactorsAcross J U V f := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  obtain ⟨l,r,he⟩ := h
  refine ⟨Function.extend e l 0,Function.extend e r 0,?_⟩
  intro x hx y hy
  rw [he x hx y hy]
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro j hj
    rw [Function.extend_apply' _ _ _ hj]
    simp
  · intro i
    rw [e.injective.extend_apply,e.injective.extend_apply]

theorem BlockKey.upper (b : BlockKey Z encode U V key) (K : Type*) [Field K] :
    FactorsAcross ↥(Z.image key) U V (truth K (Z.image encode)) := by
  classical
  let factor (T : Finset ι) (j : ↥(Z.image key)) (x : Finset ι) : K :=
    if appears Z encode key T j.val x then 1 else 0
  refine ⟨factor U,factor V,?_⟩
  intro x hx y hy
  rw [truth]
  by_cases hm : x ∪ y ∈ Z.image encode
  · rw [ite_eq_left hm]
    obtain ⟨a,ha,he⟩ := mem_image.mp hm
    let j : ↥(Z.image key) := ⟨key a,mem_image_of_mem _ ha⟩
    obtain ⟨ex,ey⟩ := splice_cut b.disjoint hx hy
    have hl : appears Z encode key U j.val x := ⟨a,ha,rfl,by rw [he,ex]⟩
    have hr : appears Z encode key V j.val y := ⟨a,ha,rfl,by rw [he,ey]⟩
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · simp [factor,hl,hr]
    · intro i _ hij
      have hh : ¬ appears Z encode key U i.val x :=
        fun hi => hij (Subtype.ext ((b.join hi hr).mp hm))
      simp [factor,hh]
  · rw [ite_eq_right hm]
    symm
    apply sum_eq_zero
    intro i _
    by_cases hl : appears Z encode key U i.val x
    · have hh : ¬ appears Z encode key V i.val y := fun hr => hm ((b.join hl hr).mpr rfl)
      simp [factor,hh]
    · simp [factor,hl]

theorem BlockKey.iff (b : BlockKey Z encode U V key) :
    FactorsAcross J U V (truth K (Z.image encode)) ↔
      (Z.image key).card ≤ Fintype.card J :=
  ⟨b.lower,fun h => (b.upper K).enlarge (by rwa [Fintype.card_coe])⟩

theorem BlockKey.bias_iff [Fintype ι] (b : BlockKey Z encode U V key)
    (hu : U ∪ V = univ) {p q : ι → K} (hne : ∀ i, p i ≠ q i) :
    FactorsAcross J U V (fun x =>
      partition (Z.image encode) (bernoulli (Channel.chooseBias p q x))) ↔
      (Z.image key).card ≤ Fintype.card J :=
  (FactorsAcross.iff_bias _ p q hne b.disjoint hu).trans b.iff

end Mettapedia.Combinatorics.WitnessRigidity
