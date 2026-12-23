import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceFaces

/-!
# The shortest certificates partition the available directions at every error
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ParityFace
open Finset LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}
variable [Fintype I] [DecidableEq I] {d : ℕ}

def Witness (f : (I → Bool) → Bool) (d : ℕ) (x : I → Bool) (s : Finset I) :=
  s.card = d ∧ Face f x s

def choices (f : (I → Bool) → Bool) (d : ℕ) (x : I → Bool) :=
  univ.filter (Witness f d x)

omit [DecidableEq I] in
theorem choice_iff {x : I → Bool} {s : Finset I} :
    s ∈ choices f d x ↔ Witness f d x s := by simp [choices]

omit [DecidableEq I] in
theorem singleton_choice (h : Extremal p f d) (hc : Faced f d) {x : I → Bool}
    (hx : p x = f x) : choices f d x = {free f x} := by
  obtain ⟨s,hs,hh⟩ := hc x
  have he := h.unique hx hs hh
  ext t
  rw [choice_iff,mem_singleton]
  exact ⟨fun ht => h.unique hx ht.1 ht.2, by rintro rfl; rw [← he]; exact ⟨hs,hh⟩⟩

omit [Fintype I] [DecidableEq I] in
theorem error_neighbor (hp : Alternates p) (h : Isolated p f) {x : I → Bool}
    (hx : p x ≠ f x) (i : I) : p (flip i x) = f (flip i x) :=
  not_not.mp fun hn => hx ((exchange hp x i (h x hx i)).mpr hn)

omit [DecidableEq I] in
theorem disjoint_choices (hp : Alternates p) (h : Extremal p f d)
    {x : I → Bool} (hx : p x ≠ f x) : (choices f d x : Set (Finset I)).PairwiseDisjoint id := by
  intro s hs t ht hn
  have ha := choice_iff.mp hs
  have hb := choice_iff.mp ht
  apply disjoint_left.mpr
  intro i hi hj
  have hh := error_neighbor hp h.isolated hx i
  exact hn ((h.unique hh ha.1 (ha.2.move hi)).trans (h.unique hh hb.1 (hb.2.move hj)).symm)

theorem cover (hp : Alternates p) (h : Extremal p f d)
    (hc : Faced f d) {x : I → Bool} (hx : p x ≠ f x) :
    (choices f d x).biUnion id = univ := by
  apply eq_univ_of_forall
  intro i
  obtain ⟨s,hs,hh⟩ := hc (flip i x)
  have he := h.unique (error_neighbor hp h.isolated hx i) hs hh
  have hi : i ∈ s := by
    rw [he,mem_free,Safe,twice]
    exact (h.isolated x hx i).symm
  exact mem_biUnion.mpr ⟨s,choice_iff.mpr ⟨hs,by simpa using hh.move hi⟩,hi⟩

theorem error_count (hp : Alternates p) (h : Extremal p f d)
    (hc : Faced f d) {x : I → Bool} (hx : p x ≠ f x) :
    (choices f d x).card * d = Fintype.card I := by
  have he := card_biUnion (disjoint_choices hp h hx)
  rw [cover hp h hc hx,card_univ] at he
  rw [he]
  change _ = ∑ s ∈ choices f d x, s.card
  rw [sum_congr (s₁ := choices f d x) rfl (fun s hs => (choice_iff.mp hs).1)]
  simp

end Mettapedia.Combinatorics.WitnessRigidity.ParityFace
