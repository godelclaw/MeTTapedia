import Mettapedia.Combinatorics.WitnessRigidity.SkipEdgeStable

/-!
# The surviving coordinates are independent isolated pairs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipEdge
open Finset CrossMass CrossRead SkipLaw SkipTrace
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable {H K : Finset (I × I)} {p q : I × I} {O : Bits I → Finset I}
variable [Fintype I]

theorem Induced.external (h : Induced G H)
    (hp : p ∈ released G H O z) (hi : Incident p i)
    (hg : G i j) (hn : ¬ Incident p j) : j ∈ freeze G H O z ∧ z j = false := by
  obtain ⟨hl,_,_,hc⟩ := mem_filter.mp hp
  exact ⟨mem_filter.mpr ⟨mem_univ _,fun q hq => h.ext hl hi hg hn q (mem_filter.mp hq).1⟩,
    hc _ _ hi hg hn⟩

theorem Induced.bonds (h : Induced G H) (hm : Pins G (freeze G H O z) z m)
    (p : released G H O z) :
    Isolated m (lhs _ p) (rhs _ p) (1/300) := by
  obtain ⟨hu,hv⟩ := endpoints p.property
  refine hm.bond hu hv ?_ ?_ (h.arc p.val (mem_filter.mp p.property).1)
  · intro j hj hn
    apply h.external p.property (Or.inl rfl) hj
    rintro (he|he)
    · subst j; exact hm.loop _ hj
    · exact hn he.symm
  · intro j hj hn
    apply h.external p.property (Or.inr rfl) hj
    rintro (he|he)
    · exact hn he.symm
    · subst j; exact hm.loop _ hj

theorem no_exterior (K : Finset (I × I)) (m : Bits I → ℝ)
    (x : Bits I) (S T : Finset I) :
    FrozenOff m x ((S \ excluded K) ∪ (T \ excluded K)) univ (lhs K) (rhs K) := by
  intro y _ i hi he
  have hn : i ∉ excluded K := by
    rcases mem_union.mp hi with hl|hr
    · exact (mem_sdiff.mp hl).2
    · exact (mem_sdiff.mp hr).2
  obtain ⟨p,hp,hg⟩ := excluded_iff.mp hn
  obtain ⟨hu,hv⟩ := he ⟨p,hp⟩ (mem_univ _)
  exact (hg.elim (fun h => hu h.symm) (fun h => hv h.symm)).elim

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipEdge
