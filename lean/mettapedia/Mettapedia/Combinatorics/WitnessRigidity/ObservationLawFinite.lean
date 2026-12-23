import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawSpread

/-!
# A finite family detects every failure of full agreement

The catalogue can be infinite. A finite list that separates the same
cross pairs as the entire catalogue suffices for exact agreement.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}
variable {f : X → ∀ i, A i} {g : Y → ∀ i, A i}

def read (s : Finset I) (z : ∀ i, A i) (i : s) : A i.val := z i.val

def Compatible (p : X → ℝ) (q : Y → ℝ) (f : X → ∀ i, A i) (g : Y → ∀ i, A i)
    (s : Finset I) := Equal p q (read s ∘ f) (read s ∘ g)

theorem compatible_iff (hp : Law p) (hq : Law q) (s : Finset I) :
    Compatible p q f g s ↔
      ∃ π, Joint p q π ∧ ∀ x y, 0 < π (x,y) → ∀ i ∈ s, f x i = g y i := by
  rw [Compatible,equal_iff hp.nn hq.nn]
  refine exists_congr fun π => and_congr_right fun _ => ?_
  exact ⟨fun h x y he i hi => congrFun (h x y he) ⟨i,hi⟩,
    fun h x y he => funext fun i => h x y he i.val i.property⟩

theorem finite_test (hp : Law p) (hq : Law q) (h : ¬Equal p q f g) :
    ∃ s : Finset I, ¬Compatible p q f g s := by
  have hn : Nonempty I := by
    by_contra! hi
    apply h
    exact agree_equal (independent hp hq) (fun _ _ _ => funext fun i => isEmptyElim i)
  obtain ⟨c,hc⟩ := assign f g
  refine ⟨univ.image c,fun he => ?_⟩
  obtain ⟨π,hπ,ha⟩ := (compatible_iff hp hq _).mp he
  apply h
  apply agree_equal hπ
  intro x y he'
  by_contra hh
  exact hc (x,y) hh (ha x y he' _ (mem_image_of_mem c (mem_univ (x,y))))

theorem deletions_of_erase (hp : Law p) (hq : Law q) {s : Finset I}
    (h : ∀ i ∈ s, Compatible p q f g (s.erase i)) :
    Deletions p q (read s ∘ f) (read s ∘ g) := by
  intro i
  obtain ⟨π,hπ,ha⟩ := (compatible_iff hp hq _).mp (h i.val i.property)
  apply agree_equal hπ
  intro x y hxy
  funext j
  exact ha x y hxy j.val.val (mem_erase.mpr
    ⟨fun he => j.property (Subtype.ext he),j.val.property⟩)

theorem small_core (hp : Law p) (hq : Law q) (h : ¬Equal p q f g) :
    ∃ s : Finset I, s.Nonempty ∧ ¬Compatible p q f g s ∧
      Deletions p q (read s ∘ f) (read s ∘ g) ∧
      2^(s.card-1) ≤ min (Fintype.card (Live p)) (Fintype.card (Live q)) := by
  obtain ⟨t,ht⟩ := finite_test hp hq h
  let candidates := t.powerset.filter fun s => ¬Compatible p q f g s
  obtain ⟨s,hs,hmin⟩ := exists_min_image candidates Finset.card
    ⟨t,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ht⟩⟩
  have ⟨hts,hn⟩ := mem_filter.mp hs
  have hne : s.Nonempty := by
    by_contra hem
    exact hn ((compatible_iff hp hq s).mpr
      ⟨_,independent hp hq,fun _ _ _ i hi => (hem ⟨i,hi⟩).elim⟩)
  have he : Deletions p q (read s ∘ f) (read s ∘ g) := by
    apply deletions_of_erase hp hq
    intro i hi
    by_contra hf
    exact (card_erase_lt_of_mem hi).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hts)),hf⟩))
  have : Nonempty s := hne.to_subtype
  exact ⟨s,hne,hn,he, by simpa using support_lower hp hq he hn⟩

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
