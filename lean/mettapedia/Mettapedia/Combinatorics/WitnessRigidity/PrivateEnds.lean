import Mettapedia.Combinatorics.WitnessRigidity.PrivateBipartite

/-!
# Forcing exposure by activating an induced matching of one label pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap SkipLaw SkipTrace SkipEdge SkipLoad
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {G : I → I → Prop} {g : ℕ}
variable {L V K : Type*} [Fintype L]
variable {e : Labels G L → V} {F : K → Finset V}
variable {side : I → Bool} {E : ℕ}
variable {C : Type*} {paint : I × I → C} {T : Finset ↥(arcs G)}

def ends (T : Finset ↥(arcs G)) : Bits I := fun i => decide (∃ a ∈ T, Incident a.val i)

theorem mem_ends {i : I} : ends T i = true ↔ ∃ a ∈ T, Incident a.val i := by
  simp [ends]

theorem activated (T : Finset ↥(arcs G)) : T ⊆ free G (ends T) := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,mem_ends.mpr ⟨i,hi,.inl rfl⟩,mem_ends.mpr ⟨i,hi,.inr rfl⟩⟩

theorem ends_direction (ht : g < T.card) : free G (ends T) ∈ directions G g := by
  have hh := ht.trans_le (card_le_card (activated T))
  rw [free_count] at hh
  exact mem_image.mpr ⟨ends T,mem_filter.mpr ⟨mem_univ _,hh.not_ge⟩,rfl⟩

theorem active_pair (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    (hi : Induced G (T.image Subtype.val))
    (p : arcs G) (hp : p ∈ free G (ends T)) : ∃ a ∈ T, p = a ∨ p = reverseArc hs a := by
  obtain ⟨_,hl,hr⟩ := mem_filter.mp hp
  obtain ⟨a,hta,ha'⟩ := mem_ends.mp hl
  obtain ⟨c,htc,hc'⟩ := mem_ends.mp hr
  have hg := mem_arcs.mp p.property
  have hac : a = c := Subtype.ext (hi.isolated
    (mem_image_of_mem _ hta) (mem_image_of_mem _ htc) ha' hc' hg)
  subst c
  have hn : p.val.1 ≠ p.val.2 := fun h => ha _ _ hg (congrArg side h)
  refine ⟨a,hta,?_⟩
  rcases ha' with hu|hu <;> rcases hc' with hv|hv
  · exact (hn (hu.symm.trans hv)).elim
  · exact .inl (Subtype.ext (Prod.ext hu.symm hv.symm))
  · exact .inr (Subtype.ext (Prod.ext hu.symm hv.symm))
  · exact (hn (hu.symm.trans hv)).elim

def pattern (hs : ∀ i j, G i j → G j i) (side : I → Bool)
    (d : Labels G L) (a : arcs G) (s : Bool) :=
  if s = side a.val.1 then d a else d (reverseArc hs a)

def reference (G : I → I → Prop) (side : I → Bool) (b : Bool → L) : Labels G L :=
  fun p => b (side p.val.1)

theorem common_pair (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    (hi : Induced G (T.image Subtype.val)) (ht : g < T.card)
    (d : Labels G L) (b : Bool → L) (hb : ∀ a ∈ T, pattern hs side d a = b) :
    d ∈ basis (directions G g) (reference G side b) := by
  refine basis_iff.mpr ⟨_,ends_direction ht,fun p hp => ?_⟩
  obtain ⟨a,h₀,he|he⟩ := active_pair hs ha hi p hp
  · rw [he,← hb a h₀]
    simp [pattern,reference]
  · have hh := ha _ _ (mem_arcs.mp a.property)
    rw [he,← hb a h₀]
    change d (reverseArc hs a) = pattern hs side d a (side a.val.2)
    simp [pattern,Ne.symm hh]

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
