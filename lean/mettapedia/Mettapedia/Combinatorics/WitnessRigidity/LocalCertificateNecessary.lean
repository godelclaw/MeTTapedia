import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawVariation

/-!
# Which coordinates must every certificate inspect?

A certificate for one accepted reading is a set of coordinates on
which agreement forces acceptance among the comparison population.
There is no bound on how a certificate is found.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}
variable {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable [Fintype I]
variable {P : (∀ i, A i) → Prop} {r s : ℕ}

def Certifies (g : Y → ∀ i, A i) (P : (∀ i, A i) → Prop)
    (z : ∀ i, A i) (S : Finset I) : Prop :=
  ∀ y, (∀ i ∈ S, z i = g y i) → P (g y)

def Bounded (f : X → ∀ i, A i) (g : Y → ∀ i, A i)
    (P : (∀ i, A i) → Prop) (r : ℕ) :=
  ∀ x, P (f x) → ∃ S : Finset I, S.card ≤ r ∧ Certifies g P (f x) S

def relevant (g : Y → ∀ i, A i) (P : (∀ i, A i) → Prop)
    (z : ∀ i, A i) (i : I) : Prop :=
  P z ∧ ∃ y, ¬ P (g y) ∧ omitAt i z = omitAt i (g y)

def necessary (g : Y → ∀ i, A i) (P : (∀ i, A i) → Prop) (z : ∀ i, A i) :=
  univ.filter (relevant g P z)

omit [Fintype X] [Fintype Y] in
theorem included {z : ∀ i, A i} {S : Finset I} (hc : Certifies g P z S) :
    necessary g P z ⊆ S := by
  intro i hi
  obtain ⟨_,_,y,hy,he⟩ := mem_filter.mp hi
  by_contra hn
  exact hy (hc y fun j hj => congrFun he ⟨j,fun hh => hn (hh ▸ hj)⟩)

omit [Fintype X] [Fintype Y] in
theorem necessary_iff {z : ∀ i, A i} (hz : P z) (i : I) :
    i ∈ necessary g P z ↔ ∀ S, Certifies g P z S → i ∈ S := by
  refine ⟨fun hi _ hc => included hc hi,fun h => ?_⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _,hz,?_⟩
  by_contra! hn
  apply notMem_erase i univ
  apply h
  intro y he
  by_contra hy
  apply hn y hy
  funext j
  exact he j.val (mem_erase.mpr ⟨j.property,mem_univ _⟩)

omit [Fintype X] [Fintype Y] in
theorem count_le (h : Bounded f g P r) (x : X) :
    ((necessary g P (f x)).card : ℝ) ≤ r * bit P (f x) := by
  by_cases hx : P (f x)
  · obtain ⟨S,hs,hc⟩ := h x hx
    simp [bit,hx]
    exact (card_le_card (included hc)).trans hs
  simp [necessary,relevant,hx,bit]

end Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
