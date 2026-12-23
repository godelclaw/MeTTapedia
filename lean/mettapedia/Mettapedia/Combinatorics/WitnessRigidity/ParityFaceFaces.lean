import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceOmit

/-!
# Faces of constant value and their free coordinate sets
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ParityFace
open Finset LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}
variable {d : ℕ}

def Face (f : (I → Bool) → Bool) (x : I → Bool) (s : Finset I) :=
  ∀ y, (∀ i ∉ s, x i = y i) → f x = f y

def Faced (f : (I → Bool) → Bool) (d : ℕ) :=
  ∀ x, ∃ s : Finset I, s.card = d ∧ Face f x s

variable {x : I → Bool} {s : Finset I} {i : I}

theorem Face.move (h : Face f x s) (hi : i ∈ s) : Face f (flip i x) s := by
  have he (j : I) (hj : j ∉ s) : x j = flip i x j :=
    (flip_away (show j ≠ i from fun e => hj (e.symm ▸ hi)) x).symm
  exact fun y hy => (h _ he).symm.trans (h y fun j hj => (he j hj).trans (hy j hj))

theorem Face.safe (h : Face f x s) (hi : i ∈ s) : Safe f x i := by
  exact h _ fun j hj => (flip_away (show j ≠ i from fun e => hj (e.symm ▸ hi)) x).symm

variable [Fintype I]

theorem Face.subset (h : Face f x s) : s ⊆ free f x :=
  fun _ hi => (mem_free _ _).mpr (h.safe hi)

theorem Faced.many (h : Faced f d) : Many f d := by
  intro x
  obtain ⟨s,hs,hh⟩ := h x
  exact hs ▸ card_le_card hh.subset

theorem Extremal.unique (h : Extremal p f d) (hx : p x = f x) (hs : s.card = d)
    (hh : Face f x s) : s = free f x :=
  eq_of_subset_of_card_le hh.subset (by rw [h.regular x hx,hs])

variable [DecidableEq I]

theorem face_iff : Face f x s ↔ Ready (Value f) x sᶜ := by
  constructor
  · intro h
    exact ⟨f x,fun y hy => (h y (fun i hi => hy i (mem_compl.mpr hi))).symm⟩
  rintro ⟨b,hb⟩ y hy
  exact (hb x (by simp)).trans (hb y (fun i hi => hy i (mem_compl.mp hi))).symm

theorem Faced.certificate (h : Faced f d) (x : I → Bool) :
    ∃ t : Finset I, t.card + d = Fintype.card I ∧ Ready (Value f) x t := by
  obtain ⟨s,hs,he⟩ := h x
  exact ⟨sᶜ,by rw [← hs,card_compl_add_card],face_iff.mp he⟩

theorem faced_iff : Faced f d ↔
    ∀ x, ∃ t : Finset I, t.card + d ≤ Fintype.card I ∧ Ready (Value f) x t := by
  constructor
  · intro h x
    obtain ⟨s,hs,he⟩ := h.certificate x
    exact ⟨s,hs.le,he⟩
  intro h x
  obtain ⟨t,ht,he⟩ := h x
  have hd : d ≤ tᶜ.card := by have := card_compl_add_card t; omega
  obtain ⟨s,hs,hh⟩ := exists_subset_card_eq hd
  refine ⟨s,hh,face_iff.mpr ?_⟩
  obtain ⟨b,hb⟩ := he
  exact ⟨b,fun y hy => hb y fun i hi => hy i (mem_compl.mpr
    (fun hx => mem_compl.mp (hs hx) hi))⟩

end Mettapedia.Combinatorics.WitnessRigidity.ParityFace
