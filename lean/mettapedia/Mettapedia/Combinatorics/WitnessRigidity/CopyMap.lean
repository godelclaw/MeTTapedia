import Mettapedia.Combinatorics.WitnessRigidity.Transport
import Mettapedia.Combinatorics.WitnessRigidity.Factors

/-!
# Signed copies, pins and degree

A label names a bit of a latent assignment. Each physical coordinate
reads one label or its complement. Labels outside the active set U are
pinned to zero. Odd multiplicity for every active label is exactly what
transports parity up to a single global sign.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

structure CopyMap (ι J : Type*) where
  label : ι → J
  inverted : ι → Bool

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {D : CopyMap ι J} {U S z : Finset J} {f : Finset ι → F}

def CopyMap.out (D : CopyMap ι J) (z : Finset J) : Finset ι :=
  univ.filter fun i => flip (D.inverted i) (bit F (D.label i) z) = 1

def CopyMap.copies (D : CopyMap ι J) (j : J) : Finset ι :=
  univ.filter fun i => D.label i = j

def CopyMap.OddOn (D : CopyMap ι J) (U : Finset J) : Prop :=
  ∀ j ∈ U, Odd (D.copies j).card

omit [Fintype J] in
theorem CopyMap.read (D : CopyMap ι J) (z : Finset J) (i : ι) :
    bit F i (D.out z) = flip (D.inverted i) (bit F (D.label i) z) := by
  rcases (is_bit _).mp (flip_bit (D.inverted i) (bit_ok (D.label i) z)) with e|e
  · have hn : i ∉ D.out z := by simp [out,e]
    rw [bit,ite_eq_right hn,e]
  · have hp : i ∈ D.out z := by simp [out,e]
    rw [bit,ite_eq_left hp,e]

omit [Fintype J] in
theorem CopyMap.affine (D : CopyMap ι J) : AffineBits F D.out := by
  intro i
  simp_rw [D.read]
  cases he : D.inverted i
  · exact LinearForm.bit F _
  · exact (LinearForm.const 1).sub (LinearForm.bit F _)

omit [Fintype J] [DecidableEq ι] in
theorem CopyMap.OddOn.cover (h : D.OddOn U) {j : J} (hj : j ∈ U) :
    ∃ i, D.label i = j := by
  obtain ⟨i,hi⟩ := card_pos.mp (h j hj).pos
  exact ⟨i,(mem_filter.mp hi).2⟩

omit [Fintype J] in
theorem CopyMap.OddOn.injective (h : D.OddOn U) (hz : z ⊆ U) (hs : S ⊆ U)
    (he : D.out z = D.out S) : z = S := by
  apply ext_bit (K := F)
  intro j
  by_cases hj : j ∈ U
  · obtain ⟨i,hi⟩ := h.cover hj
    have e := congrArg (fun x => flip (D.inverted i) (bit F i x)) he
    simp only [D.read,flip_twice,hi] at e
    exact e
  · simp [bit,notMem_mono hz hj,notMem_mono hs hj]

def CopyMap.orientation (D : CopyMap ι J) : F := ∏ i, sign (flip (D.inverted i) 0)

omit [DecidableEq ι] [DecidableEq J] [Fintype J] in
theorem CopyMap.orientation_ne (D : CopyMap ι J) : D.orientation ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  unfold sign; split <;> decide

theorem CopyMap.phase (D : CopyMap ι J) (z : Finset J) :
    (-1:F)^(D.out z).card =
      D.orientation * ∏ j ∈ z, (-1:F)^(D.copies j).card := by
  have he (i) : sign (bit F i (D.out z)) =
      sign (flip (D.inverted i) 0) * sign (bit F (D.label i) z) := by
    rw [D.read,sign_flip _ (bit_ok _ _)]
  rw [← mass_sign,mass]
  simp_rw [he]
  rw [prod_mul_distrib]
  congr 1
  rw [← prod_fiberwise univ D.label (fun i => sign (bit F (D.label i) z))]
  have e (j) : (∏ i ∈ D.copies j, sign (bit F (D.label i) z)) =
      if j ∈ z then (-1:F) ^ (D.copies j).card else 1 := by
    rw [prod_congr rfl (g := fun _ => sign (bit F j z))
      (fun i hi => by rw [(mem_filter.mp hi).2]), prod_const]
    by_cases hj : j ∈ z <;> simp [bit,sign,hj]
  exact (prod_congr rfl (fun j _ => e j)).trans
    ((prod_ite_mem univ z (fun j => (-1:F)^(D.copies j).card)).trans (by rw [univ_inter]))

theorem CopyMap.OddOn.phase (h : D.OddOn U) (hz : z ⊆ U) :
    (-1:F)^(D.out z).card = D.orientation * (-1:F)^z.card := by
  rw [D.phase, ← prod_const (s := z) (-1:F)]
  congr 1
  exact prod_congr rfl (fun j hj => (h j (hz hj)).neg_one_pow)

theorem CopyMap.phase_iff (D : CopyMap ι J) (U : Finset J) : D.OddOn U ↔
    ∀ z ⊆ U, (-1:F)^(D.out z).card = D.orientation * (-1:F)^z.card := by
  constructor
  · exact fun h _ => h.phase
  intro h j hj
  have e := h {j} (singleton_subset_iff.mpr hj)
  rw [D.phase, prod_singleton,card_singleton,pow_one] at e
  apply Nat.not_even_iff_odd.mp
  intro he
  have hn := mul_left_cancel₀ D.orientation_ne e
  rw [he.neg_one_pow] at hn
  exact (by decide : (1:F) ≠ -1) hn

end Mettapedia.Combinatorics.WitnessRigidity
