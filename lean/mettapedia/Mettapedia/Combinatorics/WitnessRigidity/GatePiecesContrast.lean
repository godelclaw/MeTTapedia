import Mettapedia.Combinatorics.WitnessRigidity.GatePiecesLarge
import Mettapedia.Combinatorics.WitnessRigidity.GatePiecesSign

/-!
# Exponential size for a positive decoder with a linear circuit for its complement
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GatePieces
open Finset DynamicCover SkipLaw SkipTrace SkipLoad Isolation
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {G : I → I → Prop}

theorem exact_near {x : CrossRead.Bits I} (h : Legal G x) : ConflictHybrid.Near G x := by
  have he : RereadGap.conflicts G x = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro ⟨i,j⟩ he
    obtain ⟨hg,hi,hj⟩ := RereadGap.conflict.mp he
    exact h hg hi hj
  simp [ConflictHybrid.Near,he]

theorem sign (h : ∀ i, ¬ G i i) :
    Selects (row h) (fun x => ¬ (edgeDAG h).yes (.inl true) x) := by
  rw [selects_iff]
  exact funext fun _ => propext not_not

/-- The gate for index false can need exponentially many gates.
The gate for index true is one of the two small witness tests.
Interchanging the terminal labels therefore changes this model. -/
theorem contrast :
    ∃ B E : ℕ, 0 < B ∧ 0 < E ∧ ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀,
      ∃ (I Q : Type) (_ : Fintype I) (_ : Fintype Q)
        (C : DAG I Q 1) (test : Bool → Q) (a : ℕ),
        Fintype.card I = m+m ∧ Fintype.card Q ≤ 101*(m+m)+2 ∧ m+m < B*a ∧
        let R := fun x j => C.yes (test j) x
        (∀ x, R x false) ∧ Valid R two ∧ Selects R (fun x => ¬ R x true) ∧
        ∀ (H : Type) [Fintype H] (k : ℕ) (D : DAG I H k) (g : H),
          k ≤ 10100*a → Selects R (D.yes g) → 2^((m+m)/E) < Fintype.card H := by
  obtain ⟨B,E,_,hb,he,_,m₀,hm₀,h⟩ := all_large
  refine ⟨B,E,hb,he,m₀,hm₀,?_⟩
  intro m hm
  obtain ⟨G,a,_,ha,hd,hu,_,hh⟩ := h m hm
  have hn : ∀ i, ¬ G i i := fun i hi => ha i i hi rfl
  have hc : Fintype.card (SkipHosts.Vertex (Fin m)) = m+m := by simp [SkipHosts.Vertex]
  refine ⟨_,EdgeGates G,inferInstance,inferInstance,edgeDAG hn,Sum.inl,a,hc,
    (edge_size hd).trans (by rw [hc]),hu,dummy hn,two_valid _,sign hn,?_⟩
  intro H _ k D g hk hs
  have eq := (selects_iff hn (D.yes g)).mp hs
  exact hh H k D g hk (fun z hz => by rwa [eq])
    (fun z hz => exact_near (by rwa [eq] at hz))

end

end Mettapedia.Combinatorics.WitnessRigidity.GatePieces
