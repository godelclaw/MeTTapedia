import Mettapedia.Combinatorics.WitnessRigidity.CutRank
import Mettapedia.Combinatorics.WitnessRigidity.FiveStates

/-!
# Sharp state counts from a central exclusion

On twice k bits reject exactly the strings of weight k. Every balanced
cut contains the complement of an identity of size k+1. This gives
a tight obstruction at k = 2 and k = 4, even for the function of
probabilities obtained using two distinct biases per bit.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J I K : Type*} [DecidableEq ι] [Fintype J] [Fintype I] [Field K]
  {U V : Finset ι} {f : Finset ι → K} {A : Finset (Finset ι)}

variable [Fintype ι] {G : Type*} [AddCommMonoid G] [DecidableEq G] {k : ℕ}

omit [Fintype ι] in
theorem AdditiveCode.factors [Fintype G] (D : AdditiveCode ι G) (K : Type*) [Field K]
    (h : Disjoint U V) (hu : U ∪ V = D.inputs) :
    FactorsAcross G U V (truth K D.valid) := by
  refine ⟨fun j x => if j = D.state x then 1 else 0,
    fun j y => if j + D.state y ∈ D.accept then 1 else 0,?_⟩
  intro x hx y hy
  have hm := mem_powerset.mpr (union_subset_union hx hy)
  rw [hu] at hm
  have he : D.state (x ∪ y) = D.state x + D.state y := sum_union (h.mono hx hy)
  rw [sum_eq_single_of_mem (D.state x) (mem_univ _)]
  · simp [truth,valid,hm,he]
  · intro j _ hj
    simp [hj]

omit [Fintype ι] in
theorem AdditiveCode.Describes.dense {D : AdditiveCode ι G} (h : D.Describes A)
    (ht : 2^k < A.card) : k < D.inputs.card := by
  by_contra! e
  exact (not_le_of_gt ht) (h.size.trans (Nat.pow_le_pow_right (by decide) e))

theorem AdditiveCode.Describes.full [Fintype G] {D : AdditiveCode ι G} (h : D.Describes A)
    (hn : Fintype.card ι = k+1) (ht : 2^k < A.card) (K : Type*) [Field K]
    (hd : Disjoint U V) (hu : U ∪ V = univ) :
    FactorsAcross G U V (truth K A) := by
  have hD : D.inputs = univ := eq_univ_of_card _ (by
    have := h.dense ht
    have := card_le_univ D.inputs
    omega)
  have he : A = D.valid := by
    have e := h.exact
    simpa [projection,hD] using e
  rw [he]
  exact D.factors K hd (hu.trans hD.symm)

def withoutLayer (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :=
  (univ : Finset ι).powerset \ powersetCard k univ

theorem mem_withoutLayer {z : Finset ι} : z ∈ withoutLayer ι k ↔ z.card ≠ k := by
  simp [withoutLayer]

theorem withoutLayer_card (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    (withoutLayer ι k).card = 2^Fintype.card ι - (Fintype.card ι).choose k := by
  rw [withoutLayer,card_sdiff_of_subset,card_powerset,card_powersetCard,card_univ]
  rw [powersetCard_eq_filter]
  exact filter_subset _ _

omit [Fintype ι] [DecidableEq ι] in
private theorem choose_sizes (hu : k ≤ U.card) :
    ∃ x : Fin (k+1) → Finset ι, (∀ i, x i ⊆ U) ∧ ∀ i, (x i).card = i := by
  have h (i : Fin (k+1)) := exists_subset_card_eq (show i.val ≤ U.card by omega)
  choose x hx he using h
  exact ⟨x,hx,he⟩

theorem withoutLayer_lower (h : Disjoint U V) (hu : k ≤ U.card) (hv : k ≤ V.card)
    (hn : (k:K) ≠ 0) (hf : FactorsAcross J U V (truth K (withoutLayer ι k))) :
    k+1 ≤ Fintype.card J := by
  obtain ⟨x,hx,he⟩ := choose_sizes hu
  obtain ⟨y,hy,hd⟩ := choose_sizes hv
  let rev (j : Fin (k+1)) : Fin (k+1) := ⟨k-j,by omega⟩
  rw [← Fintype.card_fin (k+1)]
  refine hf.exclusion x (fun j => y (rev j)) hx (fun j => hy _) ?_ ?_
  · simpa using hn
  · intro i j
    rw [mem_withoutLayer,card_union_of_disjoint (h.mono (hx i) (hy _)),he,hd]
    unfold rev
    simp only [ne_eq,Fin.ext_iff]
    omega

theorem central_bias (h : Disjoint U V) (hu : U ∪ V = univ)
    (hl : k ≤ U.card) (hr : k ≤ V.card) (hn : (k:K) ≠ 0)
    {p q : ι → K} (hne : ∀ i, p i ≠ q i)
    (hf : FactorsAcross J U V (fun x =>
      partition (withoutLayer ι k) (bernoulli (Channel.chooseBias p q x)))) :
    k+1 ≤ Fintype.card J :=
  withoutLayer_lower h hl hr hn ((FactorsAcross.iff_bias _ p q hne h hu).mp hf)

theorem central_size [Fintype G] {D : AdditiveCode ι G}
    (hn : Fintype.card ι = k+k) (hk : 0 < k)
    (ht : 2^(k+k-1) < (withoutLayer ι k).card) (hd : D.Describes (withoutLayer ι k)) :
    k+1 ≤ Fintype.card G := by
  obtain ⟨U,_,hs⟩ := exists_subset_card_eq (show k ≤ (univ : Finset ι).card by rw [card_univ]; omega)
  have hc : k ≤ Uᶜ.card := by rw [card_compl]; omega
  have he : Fintype.card ι = k+k-1+1 := by omega
  exact withoutLayer_lower disjoint_compl_right hs.ge hc (K := ℚ) (by exact_mod_cast hk.ne')
    (hd.full he ht ℚ disjoint_compl_right (by simp))

end Mettapedia.Combinatorics.WitnessRigidity
