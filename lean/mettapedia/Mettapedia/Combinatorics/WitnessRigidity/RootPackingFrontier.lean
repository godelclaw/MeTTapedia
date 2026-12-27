import Mettapedia.Combinatorics.WitnessRigidity.RootPackingClosed

/-!
# A sufficient expansion condition for prescribed sizes in rooted set systems
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RootPacking
open Finset
open scoped Classical

variable {X I : Type*}

noncomputable section

structure Partial (G : System I X) (A : Parts I X) : Prop where
  ok : ∀ i, A i = ∅ ∨ G.ok i (A i)
  sep : ∀ ⦃i j x⦄, x ∈ A i → x ∈ A j → i = j
  some : ∃ i, (A i).Nonempty

variable {G : System I X} {P A K : Parts I X} {i j r : I} {S T : Finset X} {a b : X}
    {t : I → ℕ}
variable [Fintype X] [Fintype I]

def frontier (G : System I X) (A : Parts I X) :=
  univ.filter (fun x => Free A x ∧ Touch G A x)

/-- If even one free point is unavailable, there are at least as many
distinct available points as parts. This only tests disjoint partial packings. -/
def Expands (G : System I X) :=
  ∀ ⦃A a⦄, Partial G A → Free A a → ¬ Touch G A a → Fintype.card I ≤ (frontier G A).card

omit [Fintype I] [Fintype X] in
theorem Frame.partialPack (f : Frame G t r A K) : Partial G A := by
  obtain ⟨P,p⟩ := f.extend
  have he (i : I) := (f.sub i).trans (p.incl i)
  exact ⟨f.active, fun {i j _} hi hj => p.sep (he i hi) (he j hj),
    r,G.root r,f.full ▸ G.fixed (f.part r)⟩

theorem Pack.bottleneck (p : Pack G t P) (h : ¬∃ Q, Pack G (Increases t r) Q)
    (hs : ∑ i, t i < Fintype.card X) :
    ∃ B a, Partial G B ∧ Free B a ∧ ¬ Touch G B a ∧
      (frontier G B).card < Fintype.card I ∧ (B r).card = t r := by
  obtain ⟨B,L,f,hc⟩ := p.closed h
  obtain ⟨Q,q⟩ := f.extend
  obtain ⟨a,ha⟩ := q.toPack.leftover hs
  have hl : Free L a := fun i he => ha i (q.incl i he)
  refine ⟨B,a,f.partialPack,fun i he => hl i (f.sub i he),hc _ hl,?_,?_⟩
  · refine lt_of_le_of_lt (card_le_card ?_) f.small
    intro x hx
    obtain ⟨hn,ht⟩ := (mem_filter.mp hx).2
    have hh : ∃ i, x ∈ L i := by
      by_contra! hh
      exact hc x hh ht
    obtain ⟨i,hi⟩ := hh
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨hi,hn i⟩⟩
  · rw [← f.full,f.size]

theorem Expands.grow (he : Expands G) (p : Pack G t P)
    (hs : ∑ i, t i < Fintype.card X) (r : I) : ∃ Q, Pack G (Increases t r) Q := by
  by_contra hn
  obtain ⟨B,a,hb,ha,ht,hl,_⟩ := p.bottleneck hn hs
  exact hl.not_ge (he hb ha ht)

end

end Mettapedia.Combinatorics.WitnessRigidity.RootPacking
