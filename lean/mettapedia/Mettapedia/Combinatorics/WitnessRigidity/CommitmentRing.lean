import Mettapedia.Combinatorics.WitnessRigidity.CommitmentGap
import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportCrowd

/-!
# A cycle of length one more than the sample budget

One observer asks for a shift while every other observer asks for the identity.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Commitment
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport
open scoped Classical

namespace Ring
variable {I : Type*} [Fintype I] [Nontrivial I] {m : ℕ} {j : I}

def reading (m : ℕ) (j : I) (i : I) :
    Fin (m+1) ⊕ Fin (m+1) → Fin (m+1) ⊕ Fin (m+1) :=
  Sum.elim (fun x => .inl (if i = j then finRotate _ x else x)) Sum.inl

omit [Fintype I] in
theorem separated (hm : 0 < m) (j : I) : Separate (reading m j) := by
  intro x y
  by_cases h : x = y
  · subst y
    exact ⟨j,by simp [reading,hm.ne']⟩
  obtain ⟨i,hi⟩ := exists_ne j
  exact ⟨i,by simp [reading,h,hi]⟩

omit [Fintype I] [Nontrivial I] in
theorem identity {p q : Fin (m+1) → ℝ} (i : I) (hi : i ≠ j)
    (x : Fin (m+1)) (h : AgreesOn (reading m j) p q) : p x = q x := by
  simpa [ObservationLaw.mass,reading,hi] using h i (.inl x)

omit [Fintype I] [Nontrivial I] in
theorem shift {p q : Fin (m+1) → ℝ} (x : Fin (m+1))
    (h : AgreesOn (reading m j) p q) : p x = q (finRotate _ x) := by
  simpa [ObservationLaw.mass,reading] using h j (.inl (finRotate _ x))

def whole (m : ℕ) := uniform (univ : Finset (Fin (m+1)))

theorem whole_law (m : ℕ) : Law (whole m) := uniform_law univ_nonempty

omit [Fintype I] [Nontrivial I] in
theorem agree (m : ℕ) (j : I) : AgreesOn (reading m j) (whole m) (whole m) := by
  intro i t
  cases t with
  | inl x =>
    by_cases h : i = j
    · obtain ⟨z,rfl⟩ := (finRotate _).surjective x
      simp [ObservationLaw.mass,reading,h,whole,uniform,mark]
    simp [ObservationLaw.mass,reading,h]
  | inr x => simp [ObservationLaw.mass,reading]

omit [Fintype I] in
theorem unique {p q : Fin (m+1) → ℝ} (hq : Law q) (h : AgreesOn (reading m j) p q) :
    p = whole m ∧ q = whole m := by
  obtain ⟨i,hi⟩ := exists_ne j
  have he := identity i hi (p := p) (q := q) (j := j)
  have he' : p = q := funext fun x => he x h
  subst p
  have hc := rotate_constant q (fun x => (shift x h).symm)
  suffices hh : q = whole m from ⟨hh,hh⟩
  have hu : labels (id : Fin (m+1) → Fin (m+1)) = univ := by simp [labels]
  have hs : Uses (uniform (labels (id : Fin (m+1) → Fin (m+1)))) q := by
    intro x hx
    exact ((uniform_pos.mpr (hu.symm ▸ mem_univ x)).ne' hx).elim
  have hh := uniform_of_constant hq Function.injective_id (Nat.succ_pos m) hs hc
  rwa [hu] at hh

end Ring

end Mettapedia.Combinatorics.WitnessRigidity.Commitment
