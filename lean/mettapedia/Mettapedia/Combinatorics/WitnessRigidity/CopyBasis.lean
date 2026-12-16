import Mettapedia.Combinatorics.WitnessRigidity.Extensions
import Mettapedia.Combinatorics.WitnessRigidity.ExcludedLayer

/-!
# The number of literal sources is intrinsic

A copy basis is a set of physical coordinates sufficient to read
every bit by a pin or an optionally inverted copy. A ternary Boolean
indicator in the strict band needs exactly m+2 sources. This rules
out even signed realizations at the same degree over other
characteristics.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  {D : CopyMap ι J} {U T R z : Finset J} {a : F} {f : Finset ι → F}
  {i j : J} {d m : ℕ}

variable {S : Finset ι} {K : Type*} [Field K] [DecidableEq K] {A : Finset (Finset ι)}

def CopyBasis (A : Finset (Finset ι)) (S : Finset ι) : Prop :=
  ∀ i, ∃ b : Bool, (∀ x ∈ A, bit F i x = flip b 0) ∨
    ∃ j ∈ S, ∀ x ∈ A, bit F i x = flip b (bit F j x)

theorem Encodes.basis (h : Encodes f D U (slice U T a)) :
    ∃ S, CopyBasis (hits f) S ∧ S.card ≤ U.card := by
  classical
  by_cases hu : U.Nonempty
  · obtain ⟨j,hj⟩ := hu
    obtain ⟨i,_⟩ := h.odd.cover hj
    let r (k) := if hk : k ∈ U then (h.odd.cover hk).choose else i
    refine ⟨U.image r,fun u => ?_,card_image_le⟩
    by_cases h₀ : D.label u ∈ U
    · let v := r (D.label u)
      have e : D.label v = D.label u := by
        simp only [v,r,dite_eq_left h₀]
        exact (h.odd.cover h₀).choose_spec
      refine ⟨xor (D.inverted u) (D.inverted v),.inr ⟨v,mem_image_of_mem r h₀,?_⟩⟩
      intro x hx
      obtain ⟨z,_,rfl⟩ := (h.eq _).mp (mem_hits.mp hx)
      rw [D.read,D.read,e]
      exact (show ∀ b c : Bool, ∀ z : F, flip b z = flip (xor b c) (flip c z) by decide) _ _ _
    · refine ⟨D.inverted u,.inl (fun x hx => ?_)⟩
      obtain ⟨z,hz,rfl⟩ := (h.eq _).mp (mem_hits.mp hx)
      rw [D.read,bit,ite_eq_right (notMem_mono (h.active _ hz) h₀)]
  · refine ⟨∅,fun i => ⟨D.inverted i,.inl (fun x hx => ?_)⟩,by simp⟩
    obtain ⟨z,hz,rfl⟩ := (h.eq _).mp (mem_hits.mp hx)
    rw [D.read,bit,ite_eq_right (fun he => hu ⟨_,h.active _ hz he⟩)]

theorem Encodes.basis_cover (h : Encodes f D U (slice U T a)) (ht : T ⊆ U)
    (hT : 4 ≤ T.card) (b : CopyBasis (hits f) S) : U ⊆ S.image D.label := by
  intro i hi
  obtain ⟨u,hu⟩ := h.odd.cover hi
  obtain ⟨c,hc|⟨v,hv,he⟩⟩ := b u
  · obtain ⟨y,hy,ey,_⟩ := slice_two ht hT hi hi ∅ a
    obtain ⟨z,hz,ez,_⟩ := slice_two ht hT hi hi {i} a
    have test (w) (hw : w ∈ slice U T a) : bit F i w = flip (D.inverted u) (flip c 0) := by
      have hh := hc _ (mem_hits.mpr ((h.eq _).mpr ⟨w,hw,rfl⟩))
      rw [D.read,hu] at hh
      rw [← hh,flip_twice]
    have := (ey.symm.trans (test y hy)).trans ((test z hz).symm.trans ez)
    simp [bit] at this
  · have eq := (h.column_eq ht hT (hu.symm ▸ hi) (v := v)).mp
      ⟨c,fun x hx => he x (mem_hits.mpr hx)⟩
    exact mem_image.mpr ⟨v,hv,eq.symm.trans hu⟩

theorem Indicator.basis_iff (hf : Indicator f) (hn : Fintype.card ι = d+m)
    (hd : DegreeLE f d) (lo : 2^m < weight f) (hi : 2 * weight f < 3*2^m) (k : ℕ) :
    (∃ S, CopyBasis (hits f) S ∧ S.card ≤ k) ↔ m+2 ≤ k := by
  obtain ⟨D,U,T,a,hu,ht,ht',h⟩ := (hf.thin_iff hn).mp ⟨hd,lo,hi⟩
  constructor
  · rintro ⟨S,hb,hk⟩
    have := (card_le_card (h.basis_cover ht (by omega) hb)).trans card_image_le
    omega
  · intro hk
    obtain ⟨S,hb,hs⟩ := h.basis
    exact ⟨S,hb,by omega⟩

theorem Wiring.copy_basis {L : Layer ι} {C : ι → Output ι} (w : Wiring K S C)
    (hc : (3:K) ≠ 0) : CopyBasis (hits (L.table K S C)) S := by
  have ht : (3:K) = 0 → (3:F) = 0 := fun h => (hc h).elim
  have read (u) (z) :
      WitnessRigidity.bit F u (L.out K C z) = (C u).value L F z := by
    have hv : (C u).value L F z = 0 ∨ (C u).value L F z = 1 := by
      have hh := w.valid u
      revert hh
      cases hu : C u with
      | mk col b =>
        cases col with
        | pin => intro; cases b <;> simp [Output.value,Column.value]
        | input i =>
          intro; cases b <;> by_cases he : i ∈ z <;> simp [Output.value,Column.value,WitnessRigidity.bit,he]
        | residue => exact fun hh => (hc hh).elim
    rw [w.out_change ht]
    rcases hv with a|a <;> simp [Layer.out,WitnessRigidity.bit,a]
  intro u
  have hv := w.valid u
  refine ⟨(C u).inverted,?_⟩
  generalize he : (C u).column = col at hv
  cases col with
  | pin =>
    left; intro x hx
    obtain ⟨z,_,_,rfl⟩ := w.hit.mp hx
    rw [read _ _,Output.value,he]
    rfl
  | input i =>
    refine .inr ⟨i,hv,fun x hx => ?_⟩
    obtain ⟨z,_,_,rfl⟩ := w.hit.mp hx
    rw [read _ _,read i _,Output.value,he,w.direct i hv]
    rfl
  | residue => exact (hc hv).elim

theorem Realizable.basis (a : Realizable K d A) (hn : Fintype.card ι = d+m)
    (lo : 2^m < A.card) (hi : 2*A.card < 3*2^m) (hc : (3:K) ≠ 0) :
    ∃ S, CopyBasis A S ∧ S.card = m+1 := by
  obtain ⟨S,L,C,hs,w,rfl⟩ := a.layer hn lo hi
  exact ⟨S,w.toWiring.copy_basis hc,hs⟩

theorem Indicator.no_other_field (hf : Indicator f) (hn : Fintype.card ι = d+m)
    (hd : DegreeLE f d) (lo : 2^m < weight f) (hi : 2 * weight f < 3*2^m)
    (hc : (3:K) ≠ 0) : ¬ Realizable K d (hits f) := by
  intro a
  obtain ⟨S,hb,hs⟩ := a.basis hn lo hi hc
  have := (hf.basis_iff hn hd lo hi (m+1)).mp ⟨S,hb,hs.le⟩
  omega

end Mettapedia.Combinatorics.WitnessRigidity
