import Mettapedia.Combinatorics.WitnessRigidity.Encoded
import Mettapedia.Combinatorics.WitnessRigidity.Equations

/-!
# Recovering labels and certifying copy constraints

A decoder selects one literal per active label. Consistency with the
decoded string uses one equation per two additional copies or pins.
The latent relation can be compiled separately.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  {D : CopyMap ι J} {U S z : Finset J} {f : Finset ι → F} {A : Finset (Finset J)}

/-- The oriented literal that must agree with the corresponding latent bit. -/
def CopyMap.literal (D : CopyMap ι J) (i : ι) (x : Finset ι) : F :=
  flip (D.inverted i) (bit F i x)

omit [Fintype ι] [DecidableEq J] in
theorem CopyMap.literal_ok (D : CopyMap ι J) (i : ι) (x : Finset ι) :
    D.literal i x ≠ 2 := flip_bit _ (bit_ok _ _)

omit [Fintype ι] [DecidableEq J] in
theorem CopyMap.literal_affine (D : CopyMap ι J) (i : ι) :
    LinearForm (D.literal i) := by
  unfold literal
  cases D.inverted i
  · exact LinearForm.bit F _
  · exact (LinearForm.const 1).sub (LinearForm.bit F _)

theorem CopyMap.literal_out (D : CopyMap ι J) (i : ι) (z : Finset J) :
    D.literal i (D.out z) = bit F (D.label i) z := by rw [literal,read,flip_twice]

structure Decoder (D : CopyMap ι J) (U : Finset J) (p : Finset ι → Finset J) : Prop where
  range : ∀ x, p x ⊆ U
  reads : ∀ j ∈ U, ∃ i ∈ D.copies j, ∀ x, bit F j (p x) = D.literal i x

variable {p : Finset ι → Finset J}

theorem CopyMap.OddOn.decoder (ho : D.OddOn U) : ∃ p, Decoder D U p := by
  classical
  let L (j : J) (x : Finset ι) := if hj : j ∈ U then D.literal (ho.cover hj).choose x else 0
  let p (x : Finset ι) := U.filter fun j => L j x = 1
  refine ⟨p,fun _ => filter_subset ..,?_⟩
  intro j hj
  let i := (ho.cover hj).choose
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,(ho.cover hj).choose_spec⟩,?_⟩
  intro x
  have he : L j x = D.literal i x := by simp [L,hj,i]
  rcases (is_bit _).mp (D.literal_ok i x) with e|e <;> simp [p,bit,hj,he,e]

theorem Decoder.left (h : Decoder D U p) (hz : z ⊆ U) : p (D.out z) = z := by
  apply ext_bit (K := F)
  intro j
  by_cases hj : j ∈ U
  · obtain ⟨i,hi,he⟩ := h.reads j hj
    rw [he,D.literal_out,(mem_filter.mp hi).2]
  · simp [bit,notMem_mono (h.range _) hj,notMem_mono hz hj]

theorem Decoder.affine (h : Decoder D U p) : AffineBits F p := by
  intro j
  by_cases hj : j ∈ U
  · obtain ⟨i,_,he⟩ := h.reads j hj
    simp_rw [he]
    exact D.literal_affine _
  · have he (x) : bit F j (p x) = 0 := ite_eq_right (notMem_mono (h.range _) hj)
    simp_rw [he]
    exact LinearForm.const _

theorem Decoder.block_rows (h : Decoder D U p) {j : J} (hj : j ∈ U) :
    Rows (fun x => ∀ i ∈ D.copies j, D.literal i x = bit F j (p x)) ((D.copies j).card / 2) := by
  obtain ⟨i,hi,he⟩ := h.reads j hj
  have hc : ((D.copies j).erase i).card + 1 = (D.copies j).card :=
    card_erase_add_one hi
  have hr := Rows.same ((D.copies j).erase i) D.literal (D.literal i)
    D.literal_affine (D.literal_affine i) D.literal_ok (D.literal_ok i)
  rw [hc] at hr
  apply hr.congr
  intro x
  rw [he]
  refine ⟨fun a k hk => ?_,fun a k hk => a k (mem_erase.mp hk).2⟩
  by_cases hk' : k = i
  · exact congrArg (fun l => D.literal l x) hk'
  · exact a k (mem_erase.mpr ⟨hk',hk⟩)

def CopyMap.pins (D : CopyMap ι J) (U : Finset J) : Finset ι :=
  univ.filter fun i => D.label i ∉ U

omit [DecidableEq ι] in
theorem CopyMap.partition (D : CopyMap ι J) (U : Finset J) :
    (∑ j ∈ U, (D.copies j).card) + (D.pins U).card = Fintype.card ι := by
  unfold copies pins
  rw [sum_card_fiberwise_eq_card_filter,card_filter_add_card_filter_not,card_univ]

omit [DecidableEq ι] in
theorem CopyMap.OddOn.budget (ho : D.OddOn U) :
    (∑ j ∈ U, (D.copies j).card / 2) + ((D.pins U).card + 1)/2 =
      (Fintype.card ι - U.card + 1)/2 := by
  have he (j) (hj : j ∈ U) :
      2 * ((D.copies j).card / 2) + 1 = (D.copies j).card := by
    obtain ⟨k,hk⟩ := ho j hj
    omega
  have h := sum_congr (s₁ := U) rfl he
  rw [sum_add_distrib,← mul_sum,sum_const_nat (m := 1) (fun _ _ => rfl)] at h
  have := D.partition U
  omega

theorem Decoder.rows (h : Decoder D U p) (ho : D.OddOn U) :
    Rows (fun x => D.out (p x) = x) ((Fintype.card ι - U.card + 1)/2) := by
  have h₁ := Rows.all (U := U)
    (R := fun j x => ∀ i ∈ D.copies j, D.literal i x = bit F j (p x))
    (c := fun j => (D.copies j).card / 2) (fun _ hj => h.block_rows hj)
  have h₂ := Rows.same (D.pins U) D.literal (fun _ => 0)
    D.literal_affine (LinearForm.const _) D.literal_ok (fun _ => by decide)
  rw [← ho.budget]
  apply (h₁.and h₂).congr
  intro x
  constructor
  · rintro ⟨h₁,h₂⟩
    apply ext_bit (K := F)
    intro i
    have e : D.literal i x = bit F (D.label i) (p x) := by
      by_cases hi : D.label i ∈ U
      · exact h₁ _ hi _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)
      · rw [bit,ite_eq_right (notMem_mono (h.range _) hi)]
        exact h₂ _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
    rw [D.read,← e,CopyMap.literal,flip_twice]
  · intro he
    have e (i) : D.literal i x = bit F (D.label i) (p x) := by
      exact (congrArg (D.literal i) he.symm).trans (D.literal_out i _)
    constructor
    · intro j _ i hi
      rw [e,(mem_filter.mp hi).2]
    · intro i hi
      rw [e,bit,ite_eq_right (notMem_mono (h.range _) (mem_filter.mp hi).2)]

end Mettapedia.Combinatorics.WitnessRigidity
