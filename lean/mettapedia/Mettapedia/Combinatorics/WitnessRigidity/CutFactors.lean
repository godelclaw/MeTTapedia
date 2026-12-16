import Mettapedia.Combinatorics.WitnessRigidity.ProductChannel
import Mettapedia.Combinatorics.WitnessRigidity.Systematic

/-!
# Factorizations across a cut and the effect of independent noise

A cut with J states in a linear computation induces a sum of J
products, each separating the two sides. Any product of local
channels preserves such a factorization. Invertible channels preserve
the exact set of possible widths, simultaneously at every cut.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J R : Type*} [DecidableEq ι] [CommSemiring R] [Fintype J]
  {U V x y z t : Finset ι} {f : Finset ι → R}

open Channel

/-- Each term is an arbitrary function on the left times one on the right. -/
def FactorsAcross (J : Type*) [Fintype J] (U V : Finset ι) (f : Finset ι → R) : Prop :=
  ∃ l r : J → Finset ι → R, ∀ x ⊆ U, ∀ y ⊆ V, f (x ∪ y) = ∑ j, l j x * r j y

theorem sum_union_cube (h : Disjoint U V) (f : Finset ι → R) :
    ∑ z ∈ (U ∪ V).powerset, f z =
      ∑ x ∈ U.powerset, ∑ y ∈ V.powerset, f (x ∪ y) := by
  rw [← sum_product (f := fun p : Finset ι × Finset ι => f (p.1 ∪ p.2))]
  symm
  apply sum_bij' (fun p _ => p.1 ∪ p.2) (fun z _ => (z ∩ U,z ∩ V))
  · intro p hp
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hl) (mem_powerset.mp hr))
  · intro z _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨x,y⟩ hp
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    have hx : x ⊆ U := mem_powerset.mp hl
    have hy : y ⊆ V := mem_powerset.mp hr
    simp [union_inter_distrib_right,inter_eq_left.mpr hx,inter_eq_left.mpr hy,
      disjoint_iff_inter_eq_empty.mp (h.mono_left hx),
      disjoint_iff_inter_eq_empty.mp (h.symm.mono_left hy)]
  · intro z hz
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp hz)]
  · intros; rfl

theorem Channel.entry_union (w : Kernel ι R) (h : Disjoint U V) (hx : x ⊆ U) (hy : y ⊆ V)
    (hz : z ⊆ U) (ht : t ⊆ V) :
    entry w (U ∪ V) (x ∪ y) (z ∪ t) = entry w U x z * entry w V y t := by
  rw [entry,prod_union h]
  congr 1
  · apply prod_congr rfl
    intro i hi
    have e := disjoint_left.mp h hi
    simp [bit,notMem_mono hy e,notMem_mono ht e]
  · apply prod_congr rfl
    intro i hi
    have e := disjoint_left.mp h.symm hi
    simp [bit,notMem_mono hx e,notMem_mono hz e]

theorem FactorsAcross.act (hf : FactorsAcross J U V f) (h : Disjoint U V) (w : Kernel ι R) :
    FactorsAcross J U V (Channel.act w (U ∪ V) f) := by
  obtain ⟨l,r,he⟩ := hf
  refine ⟨fun j => Channel.act w U (l j),fun j => Channel.act w V (r j),?_⟩
  intro x hx y hy
  rw [Channel.act,sum_union_cube h]
  simp only [Channel.act,sum_mul]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := U.powerset)]
  apply sum_congr rfl
  intro z hz
  rw [sum_comm (s := univ) (t := V.powerset)]
  apply sum_congr rfl
  intro t ht
  rw [entry_union w h hx hy (mem_powerset.mp hz) (mem_powerset.mp ht),
    he z (mem_powerset.mp hz) t (mem_powerset.mp ht),mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem FactorsAcross.iff_of_cancel (a b : Kernel ι R) (hc : Cancels a b)
    (h : Disjoint U V) :
    FactorsAcross J U V (Channel.act b (U ∪ V) f) ↔ FactorsAcross J U V f := by
  refine ⟨fun hb => ?_,fun hf => hf.act h b⟩
  obtain ⟨l,r,he⟩ := hb.act h a
  exact ⟨l,r,fun x hx y hy => (hc.inverse (union_subset_union hx hy) f).symm.trans (he x hx y hy)⟩

/-- Even two allowed probabilities per bit suffice, in the sense of
preserving the entire factorization profile across all cuts. -/
theorem FactorsAcross.iff_bias {K : Type*} [Field K] [Fintype ι] (A : Finset (Finset ι))
    (p q : ι → K) (hne : ∀ i, p i ≠ q i)
    (h : Disjoint U V) (hu : U ∪ V = univ) :
    FactorsAcross J U V (fun x => partition A (bernoulli (chooseBias p q x))) ↔
      FactorsAcross J U V (truth K A) := by
  have he := iff_of_cancel (f := truth K A) (J := J) _ _ (undo_trial hne) h
  have e : Channel.act (trial p q) univ (truth K A) =
      fun x => partition A (bernoulli (chooseBias p q x)) := funext (trial_act A p q)
  rwa [hu,e] at he

end Mettapedia.Combinatorics.WitnessRigidity
