import Mettapedia.Combinatorics.WitnessRigidity.PortLineXor

/-!
# The circuit part of the code has a unique extension independent of the center
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead SkipLaw SkipTrace SkipEdge SkipLoad RereadGap TripleCNF
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I : Type} {m : ℕ} {s : Slots I I m}

variable {z : Bits (Site I m)} {i : I} {a b : Bool}

abbrev Static (I : Type) (m : ℕ) :=
  Unit ⊕ (I × Addr) ⊕ (I × Addr × Fin m × Bool × Bool) ⊕
  (I × Bool × Bool × PairBits × Fin 3) ⊕ (I × Bool × Half × Fin 3) ⊕
  (I × Byte × Fin 3)

def gates (s : Slots I I m) : Grid (Site I m) (Static I m)
  | .inl _ => TripleCNF.unit none true
  | .inr (.inl (i,a)) => TripleCNF.unit (prefixAt i a 0) false
  | .inr (.inr (.inl (i,a,t,b,c))) => nextRows s i a t (b,c)
  | .inr (.inr (.inr (.inl (i,a,b,p,t)))) => pairRows i a b p t
  | .inr (.inr (.inr (.inr (.inl (i,a,p,t))))) => halfRows i a p t
  | .inr (.inr (.inr (.inr (.inr (i,p,t))))) => byteRows i p t

theorem gates_iff (s : Slots I I m) (z : Bits (Site I m)) :
    models (gates s) z ↔ Reads s z ∧ Decodes z := by
  simp only [models,Static,Sum.forall,Prod.forall,forall_const,gates,TripleCNF.unit_iff,
    Reads,Decodes,and_assoc]

theorem canonical (h : Reads s z) (hc : Decodes z) :
    z = wire s (data z) := by
  funext t
  rcases t with _|⟨i,a|⟨a,k⟩|⟨a,b,p⟩|⟨a,p⟩|p⟩
  · exact h.1
  · rfl
  · exact read_eq h i a k
  · exact Bool.eq_iff_iff.mpr ((pair_eq hc i a b p).trans decide_eq_true_iff.symm)
  · exact Bool.eq_iff_iff.mpr ((half_eq hc i a p).trans decide_eq_true_iff.symm)
  · exact Bool.eq_iff_iff.mpr ((byte_eq hc i p).trans decide_eq_true_iff.symm)

theorem static_iff (s : Slots I I m) (z : Bits (Site I m)) :
    models (gates s) z ↔ ∃! y, wire s y = z := by
  constructor
  · intro h
    obtain ⟨hr,hc⟩ := (gates_iff ..).mp h
    refine ⟨data z,(canonical hr hc).symm,?_⟩
    rintro u rfl
    rfl
  rintro ⟨y,rfl,_⟩
  exact (gates_iff ..).mpr ⟨wire_reads ..,wire_decodes ..⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
