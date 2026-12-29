import Mettapedia.Combinatorics.WitnessRigidity.IsolationPartition

/-!
# One valid filter list obstructing every decoder on separated edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection LabelCover
open scoped Classical

noncomputable section

variable {I Y K L : Type*} {G : I → I → Prop} {side : I → Bool}
variable {F : K → Finset Y} {T : I → Finset L} {d : Y}

theorem extract_sublist {J : Type*} {g : Y → L} {H : J → Finset Y}
    (h : Extracts T g d G (Sum.elim F H)) : Extracts T g d G F := by
  obtain ⟨yes,hy⟩ := h
  exact ⟨yes ∘ Sum.inl,fun x k => hy x (.inl k)⟩

theorem extend_valid {X J : Type*} {R : X → Y → Prop}
    {H : J → Finset Y} (hh : Valid R H) (F : K → Finset Y) :
    Valid R (Sum.elim F H) := by
  intro x hx
  obtain ⟨k,hk⟩ := hh x hx
  exact ⟨.inr k,hk⟩

/-- All witness bits and hence these affine filters are fixed before
the graph, its incidence labels and the common witness are chosen. -/
theorem affine_barrier {X : Type*} [Fintype X] [Fintype Y] {a b s : ℕ}
    (hy : Fintype.card Y = a + b) (hx : Fintype.card X ≤ 2^s) (R : X → Bits Y → Prop) :
    ∃ F : Bits (Fin a) ⊕ Menu (Fintype.card Y) s → Finset (Bits Y),
      (∀ k, Affine (F k)) ∧ Valid R F ∧
        ∀ {I L : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool} {T : I → Finset L},
          Across G side → 2 * 2^b ≤ (arcs G).card → Represents T (Legal G) →
          ∀ (g : Bits Y → L) (d : Bits Y), ¬ Extracts T g d G F := by
  obtain ⟨H,ha,hv⟩ := Isolation.universal hx R
  obtain ⟨F,hf,hp⟩ := affine_partition hy
  refine ⟨Sum.elim F H,?_,extend_valid hv F,?_⟩
  · rintro (k|k)
    · exact hf k
    · exact ha k
  intro I L _ G side T hside hs ht g d he
  exact hp.blocks hside hs ht g d (extract_sublist he)

/-- With arbitrary filters any cardinal fit suffices, without rounding
the sides of the partition to powers of two. -/
theorem mixed_barrier {X J : Type*} [Fintype Y] [Fintype K] {m : ℕ}
    (hy : Fintype.card Y ≤ Fintype.card K * m)
    {R : X → Y → Prop} {H : J → Finset Y} (hh : Valid R H) :
    ∃ F : K ⊕ J → Finset Y, Valid R F ∧
        ∀ {I L : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool} {T : I → Finset L},
          Across G side → m ≤ 49 * Fintype.card I → Rich G → Represents T (Legal G) →
          ∀ (g : Y → L) (d : Y), ¬ Extracts T g d G F := by
  obtain ⟨F,hp⟩ := partition hy
  refine ⟨Sum.elim F H,extend_valid hh F,?_⟩
  intro I L _ G side T ha hm hg ht g d he
  exact hp.rich ha hm hg ht g d (extract_sublist he)

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
