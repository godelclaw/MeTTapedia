import Mettapedia.Combinatorics.WitnessRigidity.ThreeState

/-!
# All one-bit queries by prefix and suffix products

Delete one label and combine the remaining left and right check tables.
The result gives both unnormalized marginals and hence every unary query
on every occurrence of this label. No weight is divided out.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J G R : Type*} [DecidableEq J] [CommSemiring R] [AddCommGroup G]
  {U V W : Finset J} {j : J}

theorem convolution_coeff [Fintype G] (v w : AddMonoidAlgebra R G) (a : G) :
    (v * w).coeff a = ∑ b, v.coeff b * w.coeff (a - b) := by
  classical
  rw [AddMonoidAlgebra.coeff_mul,Finsupp.sum_fintype _ _ (by simp)]
  apply sum_congr rfl
  intro b _
  rw [Finsupp.sum_fintype _ _ (by simp)]
  have he (d : G) : b + d = a ↔ d = a - b := by rw [eq_sub_iff_add_eq,add_comm]
  simp [he]

theorem omitted_coeff [Fintype G] (hd : Disjoint V W) (hu : U.erase j = V ∪ W)
    (c : J → G) (w : J → F → R) (a : G) :
    (enumerator (U.erase j) c w).coeff a =
      ∑ b, (enumerator V c w).coeff b * (enumerator W c w).coeff (a - b) := by
  rw [hu,enumerator_union hd,convolution_coeff]

def reweight (w : J → F → R) (j : J) (q : F → R) (k : J) (b : F) : R :=
  w k b * if k = j then q b else 1

variable [Fintype J]

theorem mass_reweight (w : J → F → R) (j : J) (q : F → R) (z : Finset J) :
    mass (reweight w j q) z = mass w z * q (bit F j z) := by
  unfold mass reweight
  rw [prod_mul_distrib]
  congr 1
  rw [prod_eq_single_of_mem j (mem_univ _) (fun _ _ hn => ite_eq_right hn),ite_eq_left rfl]

theorem fibre_query [DecidableEq G] (hj : j ∈ U) (c : J → G) (w : J → F → R)
    (a : G) (q : F → R) :
    (∑ z ∈ fibre U c a, mass w z * q (bit F j z)) = pins U w *
      (w j 0 * q 0 * (enumerator (U.erase j) c w).coeff a +
       w j 1 * q 1 * (enumerator (U.erase j) c w).coeff (a - c j)) := by
  have hp : pins U (reweight w j q) = pins U w := by
    apply prod_congr rfl
    intro k hk
    have hn : k ≠ j := by rintro rfl; exact (mem_sdiff.mp hk).2 hj
    simp [reweight,hn]
  have hv : enumerator (U.erase j) c (reweight w j q) = enumerator (U.erase j) c w := by
    apply prod_congr rfl
    intro k hk
    simp [reweight,(mem_erase.mp hk).1]
  have he := enumerator_step (notMem_erase j U) c (reweight w j q) a
  rw [insert_erase hj,hv] at he
  simp_rw [← mass_reweight]
  rw [← partition,partition_fibre,hp,he]
  simp [reweight]

variable [Fintype ι] [DecidableEq ι] {D : CopyMap ι J} {f : Finset ι → F}
  {A : Finset (Finset J)} {i : ι}

theorem Encodes.sum_query (h : Encodes f D U A) (w : ι → F → R) (i : ι) (q : F → R) :
    (∑ y ∈ models f, mass w y * q (bit F i y)) =
      ∑ z ∈ A, mass (D.collect w) z * q (flip (D.inverted i) (bit F (D.label i) z)) := by
  have hi : Set.InjOn D.out (A : Set (Finset J)) :=
    fun _ hx _ hy => h.odd.injective (h.active _ hx) (h.active _ hy)
  rw [h.models_eq,sum_image hi]
  exact sum_congr rfl fun z _ => by rw [D.pull,D.read]

theorem Encodes.active_query [DecidableEq G] {c : J → G} {a : G}
    (h : Encodes f D U (fibre U c a)) (hi : D.label i ∈ U) (w : ι → F → R) (q : F → R) :
    (∑ y ∈ models f, mass w y * q (bit F i y)) =
      let v := D.collect w
      let k := D.label i
      let r := (enumerator (U.erase k) c v).coeff
      pins U v * (v k 0 * q (flip (D.inverted i) 0) * r a +
        v k 1 * q (flip (D.inverted i) 1) * r (a - c k)) := by
  rw [h.sum_query]
  exact fibre_query hi c (D.collect w) a fun b => q (flip (D.inverted i) b)

omit [Fintype J] in
theorem Encodes.pinned_query (h : Encodes f D U A) (hi : D.label i ∉ U)
    (w : ι → F → R) (q : F → R) :
    (∑ y ∈ models f, mass w y * q (bit F i y)) =
      partition (models f) w * q (flip (D.inverted i) 0) := by
  rw [partition,sum_mul]
  apply sum_congr rfl
  intro y hy
  obtain ⟨z,hz,rfl⟩ := (h.eq _).mp (mem_filter.mp hy).2
  rw [D.read,bit,ite_eq_right (notMem_mono (h.active _ hz) hi)]

end Mettapedia.Combinatorics.WitnessRigidity
