import Mettapedia.Combinatorics.WitnessRigidity.Decoder
import Mettapedia.Combinatorics.WitnessRigidity.Thin

/-!
# The exact row cost of near-minimum ternary indicators

Compile a relation on labels by composing each row with a decoder and
adding the copy constraints. Below three halves of minimum support, the
resulting number of rows is best possible even among unrestricted affine
systems on the same variables.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  {D : CopyMap ι J} {U S z : Finset J} {f : Finset ι → F} {A : Finset (Finset J)}

variable {m d r : ℕ} {a : F}

omit [Fintype ι] [DecidableEq ι] [DecidableEq J] in
theorem LinearForm.mul_right {K : Type*} [Field K] {u : Finset ι → K}
    (hu : LinearForm u) (c : K) : LinearForm (fun x => u x * c) := by
  obtain ⟨a,b,h⟩ := hu
  exact ⟨a*c,fun i => b i * c,by intro x; dsimp; rw [h,add_mul,sum_mul]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem LinearForm.comp [Fintype J] {K : Type*} [Field K] {u : Finset J → K}
    {p : Finset ι → Finset J} (hu : LinearForm u) (hp : AffineBits K p) :
    LinearForm (fun x => u (p x)) := by
  obtain ⟨a,b,h⟩ := hu
  have he (x) : u (p x) = a + ∑ j, WitnessRigidity.bit K j (p x) * b j := by
    rw [h]
    simp only [WitnessRigidity.bit,ite_mul,one_mul,zero_mul,sum_ite_mem _ _ b,univ_inter]
  simp_rw [he]
  exact (LinearForm.const _).add (LinearForm.sum (u := fun j x => WitnessRigidity.bit K j (p x) * b j)
    (fun j _ => (hp j).mul_right _))

omit [Fintype ι] [DecidableEq ι] in
theorem Rows.comp [Fintype J] {P : Finset J → Prop} {p : Finset ι → Finset J}
    (h : Rows P r) (hp : AffineBits F p) : Rows (fun x => P (p x)) r := by
  obtain ⟨E,hE,hp'⟩ := h
  exact ⟨fun i x => E i (p x),fun i => (hE i).comp hp,fun _ => hp' _⟩

theorem Encodes.decode_iff (he : Encodes f D U A) {p : Finset ι → Finset J}
    (hp : Decoder D U p) (x : Finset ι) :
    f x ≠ 0 ↔ D.out (p x) = x ∧ p x ∈ A := by
  rw [he.eq]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [hp.left (he.active z hz)]
    exact ⟨rfl,hz⟩
  · exact fun h => ⟨p x,h.2,h.1⟩

theorem Encodes.compile [Fintype J] (he : Encodes f D U A)
    {P : Finset J → Prop} (hp : Rows P r) (hs : ∀ z ⊆ U, z ∈ A ↔ P z) :
    Rows (fun x => f x ≠ 0) ((Fintype.card ι - U.card + 1)/2 + r) := by
  obtain ⟨p,hp'⟩ := he.odd.decoder
  apply ((hp'.rows he.odd).and (hp.comp hp'.affine)).congr
  intro x
  rw [he.decode_iff hp',hs _ (hp'.range _)]

theorem Encodes.slice_rows [Fintype J] (he : Encodes f D U (slice U S a)) :
    Rows (fun x => f x ≠ 0) ((Fintype.card ι - U.card + 1)/2 + 1) := by
  let L (z : Finset J) := ((z ∩ S).card : F) - a
  have hl : LinearForm L := by
    refine ⟨-a,fun j => if j ∈ S then 1 else 0,?_⟩
    intro z
    rw [sum_ite_mem z S (fun _ => (1:F))]
    simp [L,sub_eq_neg_add]
  exact he.compile hl.row (by intro z hz; simp [mem_slice,hz,L,sub_eq_zero])

theorem Encodes.cube_rows [Fintype J] (he : Encodes f D U U.powerset) :
    Rows (fun x => f x ≠ 0) ((Fintype.card ι - U.card + 1)/2) :=
  he.compile (Rows.empty 0) (by intro z hz; simp [hz])

theorem Presents.as_cube {Y : Finset ι} {C : Layout ι}
    (h : Presents f Y C (fun _ => 0)) (ho : C.OddInputs Y) :
    Encodes f C.copies (Y.image inputTag) (Y.image inputTag).powerset := by
  refine ⟨?_,fun _ hz => mem_powerset.mp hz,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact ho i hi
  intro x
  rw [h.support,Layout.fibre_bit _ _ (by decide : (0:F) ≠ 2),mem_singleton]
  constructor
  · intro hx
    refine ⟨pack Y (x ∩ Y) 0 0,mem_powerset.mpr ?_,?_⟩
    · intro s hs
      obtain ⟨hs,he⟩ := mem_filter.mp hs
      simp only [labels,mem_insert] at hs
      rcases hs with rfl|rfl|hs
      · exact (zero_ne_one he).elim
      · exact (zero_ne_one he).elim
      · exact hs
    · exact (C.out_eq (pack_read inter_subset_right (by decide : (0:F) ≠ 2)
        (by decide : (0:F) ≠ 2))).trans hx.symm
  · rintro ⟨z,hz,rfl⟩
    have hz' := mem_powerset.mp hz
    have hsub : z ⊆ labels Y := fun _ h' =>
      mem_insert_of_mem (mem_insert_of_mem (hz' h'))
    have e (b : Bool) : bit F (.inr b) z = 0 := by
      exact ite_eq_right (notMem_mono hz' (by simp [inputTag]))
    have hr := fun s => (unpack_read hsub s).symm
    simp only [e] at hr
    rw [C.out_eq hr,h.valid.recover (unpack_subset hsub)]

theorem Indicator.minimum_cube (hf : Indicator f) (hn : Fintype.card ι = d+m)
    (hd : DegreeLE f d) (hw : weight f = 2^m) :
    ∃ (D : CopyMap ι (Source ι)) (U : Finset (Source ι)),
      U.card = m ∧ Encodes f D U U.powerset := by
  obtain ⟨Y,C,hy,hC,ho,_⟩ := hf.minimum hd hn hw
  exact ⟨_,_,(card_image_of_injective _ inputTag_inj).trans hy,hC.as_cube ho⟩

omit [DecidableEq ι] in
theorem CopyMap.OddOn.le (ho : D.OddOn U) : U.card ≤ Fintype.card ι := by
  have he : U ⊆ univ.image D.label := by
    intro j hj
    obtain ⟨i,hi⟩ := ho.cover hj
    exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  exact (card_le_card he).trans (card_image_le.trans (card_univ.le))

/-- The ceiling of half the degree is the minimum number of simultaneous
affine checks on the physical bits. This includes the minimum support. -/
theorem Indicator.rows_iff (hf : Indicator f) (hn : Fintype.card ι = d+m)
    (hd : DegreeLE f d) (lo : 2^m ≤ weight f) (hi : 2 * weight f < 3 * 2^m) :
    Rows (fun x => f x ≠ 0) r ↔ d ≤ 2*r := by
  constructor
  · intro hr
    have := Nat.two_pow_pos m
    by_contra! h
    exact hd.tight hn (by omega) (by omega) _ h (hr.degree hf)
  intro hr
  rcases lo.eq_or_lt with he|hl
  · obtain ⟨D,U,hu,h⟩ := hf.minimum_cube hn hd he.symm
    exact h.cube_rows.mono (by omega)
  · obtain ⟨D,U,S,a,hu,_,h⟩ := hf.thin_slice hn hd hl hi
    have := h.odd.le
    exact h.slice_rows.mono (by omega)

theorem Indicator.affine_system_iff (hf : Indicator f) (hn : Fintype.card ι = d+m)
    (hd : DegreeLE f d) (lo : 2^m ≤ weight f) (hi : 2 * weight f < 3 * 2^m) :
    (∃ (a : Fin r → ι → F) (b : Fin r → F), f = system a b) ↔ d ≤ 2*r := by
  rw [← hf.system_iff,hf.rows_iff hn hd lo hi]

/-- At fixed even degree the two second-weight classes are realized by
systems with the corresponding number of rows, and conversely. -/
theorem Indicator.system_second_iff (hf : Indicator f)
    (hn : Fintype.card ι = 2*r + m) :
    ((∃ (a : Fin r → ι → F) (b : Fin r → F), f = system a b) ∧
      4 * weight f = 5 * 2^m) ↔ TwoForms f m := by
  rw [← hf.second_iff hn,← hf.system_iff]
  constructor
  · exact fun ⟨h,hw⟩ => ⟨h.degree hf,hw⟩
  · rintro ⟨hd,hw⟩
    have := Nat.two_pow_pos m
    exact ⟨(hf.rows_iff hn hd (by omega) (by omega)).mpr le_rfl,hw⟩

end Mettapedia.Combinatorics.WitnessRigidity
