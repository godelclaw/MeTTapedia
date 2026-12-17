import Mettapedia.Combinatorics.WitnessRigidity.Inverse
import Mettapedia.Combinatorics.WitnessRigidity.DecoderTradeoff

/-!
# Pinning in a quadratic decoder

An indicator attaining minimum weight with degree two is either unchanged
by complementing the whole word or fixes two letters. The odd copy block
theorem rules out a single pin together with a single duplicate.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation

variable {J : Type*} [Fintype J] [DecidableEq J] {m : ℕ} {f : Finset J → F}

def literal (i : J) (b : Bool) (x : Finset J) : F := flip b (bit F i x)

omit [Fintype J] in
theorem literal_values (i : J) (b : Bool) (x : Finset J) :
    literal i b x = 0 ∨ literal i b x = 1 := by
  cases b <;> by_cases h : i ∈ x <;> simp [literal,flip,bit,h]

omit [Fintype J] in
theorem literal_linear (i : J) (b : Bool) : LinearForm (literal i b) := by
  cases b
  · exact LinearForm.bit F i
  · exact (LinearForm.const _).sub (LinearForm.bit F i)

omit [Fintype J] in
theorem literal_inj (i : J) (b : Bool) {x y : Finset J}
    (eq : literal i b x = literal i b y) : i ∈ x ↔ i ∈ y := by
  have t := congrArg (flip b) eq
  simp only [literal,flip_twice] at t
  simpa [bit] using (congrArg (· = (1:F)) t).to_iff

theorem two_pins (hf : Indicator f) (hn : Fintype.card J = 2 + m)
    (hd : DegreeLE f 2) (hw : weight f = 2^m) {x : Finset J}
    (pos : f x ≠ 0) (neg : f xᶜ = 0) :
    ∃ (i j : J) (a b : Bool), i ≠ j ∧
      ∀ z, f z ≠ 0 → literal i a z = 1 ∧ literal j b z = 1 := by
  obtain ⟨Y,C,hy,hC,odd,src⟩ := hf.minimum hd hn hw
  have eq (z) : f z ≠ 0 ↔ z = C.encode (z ∩ Y) 0 0 := by
    rw [hC.support,Layout.fibre_bit _ _ (by decide : (0:F) ≠ 2),mem_singleton]
  have pin : ∃ i, (C i).src = .inl none := by
    by_contra! h
    apply (eq xᶜ).mpr _ neg
    apply Layout.eq_encode (by decide) (by decide)
    intro i
    obtain ⟨_|k,e⟩ := src i
    · exact (h i e).elim
    have r := C.bit_encode (x ∩ Y) (by decide : (0:F) ≠ 2) (by decide : (0:F) ≠ 2) i
    rw [← (eq x).mp pos] at r
    have hk := hC.valid.inputs i k e
    unfold Wire.value at r ⊢
    rw [e] at r ⊢
    cases t : (C i).invert <;> by_cases a : k ∈ x <;> by_cases b : i ∈ x <;>
      simp [sourceValue,read,bit,flip,t,a,b,hk] at r ⊢
  obtain ⟨i,hi⟩ := pin
  have ni : i ∉ Y := by
    intro u
    rw [hC.valid.direct i u] at hi
    simp at hi
  have n : Yᶜ.card = 2 := by rw [card_compl,hn,hy]; omega
  obtain ⟨j,hj⟩ := card_eq_one.mp
    (show (Yᶜ.erase i).card = 1 by rw [card_erase_of_mem (mem_compl.mpr ni),n])
  have pair : Yᶜ = {i,j} := by rw [← hj,insert_erase (mem_compl.mpr ni)]
  have out := mem_erase.mp (show j ∈ Yᶜ.erase i by simp [hj])
  have nj := mem_compl.mp out.2
  have hpin : (C j).src = .inl none := by
    obtain ⟨_|k,e⟩ := src j
    · exact e
    have hk := hC.valid.inputs j k e
    have ne : j ≠ k := fun he => nj (he.symm ▸ hk)
    have H : C.block (.inl (some k)) = {j,k} := by
      ext t
      by_cases a : t ∈ Y
      · have d : t ≠ j := fun b => nj (b ▸ a)
        simp [Layout.block,hC.valid.direct t a,d]
      have h : t ∈ ({i,j} : Finset J) := pair ▸ mem_compl.mpr a
      rcases mem_insert.mp h with rfl|h
      · have d : t ≠ k := fun b => a (b.symm ▸ hk)
        simp [Layout.block,hi,out.1.symm,d]
      · simp [Layout.block,mem_singleton.mp h,e]
    have o := odd _ hk
    rw [Layout.mult,H,card_pair ne] at o
    exact absurd o (by decide)
  refine ⟨i,j,!(C i).invert,!(C j).invert,out.1.symm,fun z hz => ?_⟩
  have p (k : J) (he : (C k).src = .inl none) : literal k (!(C k).invert) z = 1 := by
    have r := C.bit_encode (z ∩ Y) (by decide : (0:F) ≠ 2) (by decide : (0:F) ≠ 2) k
    rw [← (eq z).mp hz] at r
    unfold literal
    rw [r,Wire.value,he]
    cases (C k).invert <;> simp [sourceValue,read,flip]
  exact ⟨p i hi,p j hpin⟩

end Mettapedia.Combinatorics.WitnessRigidity.Observation
