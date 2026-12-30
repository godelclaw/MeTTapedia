import Mettapedia.Combinatorics.WitnessRigidity.FiberMonitorUnion

/-!
# Reading and decoding from a cell-dependent program and interpretation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
open Finset CrossRead SkipProgram ResidualMemory SkipLaw SkipTrace SkipLoad FiniteCoupling
open scoped Classical

noncomputable section


variable {I Q A : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {M : Machine I Q} {q l b r : ℕ} {f g : Test I}

variable [Fintype A] {cell branch : A → Test I}

structure Covers (G : I → I → Prop) (cell branch : A → Test I) : Prop where
  positive : ∀ x, Legal G x → ∃ a, branch a x ∧ cell a x
  negative : ∀ a x, branch a x → cell a x → Allowed G x

theorem Covers.cost (hc : Covers G cell branch) (hh : Hard G side l)
    (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    {size width : A → ℕ} (hm : ∀ a, Fits (branch a) (size a))
    (hw : ∀ a, Width (cell a) (width a))
    (hb : ∀ a, volume (Fintype.card I) (size a)*width a ≤ 2^(3*l+1)) :
    2^l ≤ Fintype.card A :=
  cover (branch := fun a x => branch a x ∧ cell a x) hh hs ha hc.positive
    (fun a x h => hc.negative a x h.1 h.2) (fun a => (hm a).check (hw a) (hb a))

theorem Covers.bank (hc : Covers G cell branch) (hh : Hard G side l)
    (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    {B : A → Type} (P : ∀ a, Machine I (B a)) (hm : ∀ a, Wins (P a) = branch a)
    {width : A → ℕ} (hw : ∀ a, Width (cell a) (width a))
    (hA : Fintype.card A < 2^l) :
    ∃ a, 2^(3*l+1) < volume (Fintype.card I)
      (Fintype.card (ResidualMemory.bank (P a)))*width a := by
  by_contra! h
  apply hA.not_ge
  refine hc.cost hh hs ha (fun a => ?_) hw h
  obtain ⟨M,_,hf,he⟩ := ResidualMemory.compile (P a)
  exact ⟨_,inferInstance,M,hf,he.trans (hm a),le_rfl⟩

theorem Covers.free (hc : Covers G cell branch) (hh : Hard G side l)
    (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    {B : A → Type} [∀ a, Fintype (B a)] (P : ∀ a, Machine I (B a))
    (hm : ∀ a, Wins (P a) = branch a) (hf : ∀ a, Free (P a))
    {width : A → ℕ} (hw : ∀ a, Width (cell a) (width a))
    (hA : Fintype.card A < 2^l) :
    ∃ a, 2^(3*l+1) < volume (Fintype.card I) (Fintype.card (B a))*width a := by
  by_contra! h
  exact hA.not_ge (hc.cost hh hs ha
    (fun a => ⟨_,inferInstance,P a,hf a,hm a,le_rfl⟩) hw h)
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
