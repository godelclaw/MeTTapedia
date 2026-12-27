import Mettapedia.Combinatorics.WitnessRigidity.TaggedWitnessAntichain

/-!
# Nested rows that admit restriction to every tag
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TaggedChain
open Finset Priced TaggedWitness
open scoped Classical

variable {I P : Type*} {k d : ℕ}

abbrev Row (I : Type*) (k : ℕ) := Fin (k+1) ⊕ (I × Fin (k+1))
abbrev Test (I : Type*) (k : ℕ) := I × Fin (k+1)

def hit : Row I k → Test I k → Prop
  | .inl j, x => x.2 ≤ j
  | .inr z, x => x.1 = z.1 ∧ x.2 ≤ z.2

def cost : Row I k → ℕ
  | .inl j => j.val
  | .inr z => k + 1 + (k - z.2.val)

def pin (i : I) : Row I k → Row I k
  | .inl j => .inr (i,j)
  | .inr z => .inr z

abbrev localHit (i : I) := TaggedWitness.slice (hit (I := I) (k := k)) Prod.fst i

variable [Fintype I]

theorem pins : Pins (hit (k := k)) univ Prod.fst (pin (I := I)) := by
  refine ⟨fun _ _ _ => mem_univ _,?_⟩
  rintro i (j|z) _ ⟨x,hx⟩ y
  · rfl
  have eq := hx.1.symm.trans hx.2.1
  subst i
  simp [hit,pin,TaggedWitness.slice]

theorem cap [LinearOrder P] (p : Row I k → P) (i : I) :
    width (localHit i) (fixed p) univ ≤ k+1 := by
  obtain ⟨w,x,_,h⟩ := sorted_pattern
    (le_refl (width (localHit i) (fixed p) univ))
  have inj : Function.Injective (fun j => (x j).2) := by
    intro a b eq
    exact h.columns (fun _ _ => le_total _ _)
      (Prod.ext ((h.2.2.1 a).1.trans (h.2.2.1 b).1.symm) eq)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

theorem local_eq (i : I) :
    width (localHit (k := k) i) (fixed cost) univ = k+1 := by
  refine le_antisymm (cap _ i) ?_
  have h : Pattern (localHit i) (univ : Finset (Row I k)) Sum.inl (fun j => (i,j))
      (fun a b => a.val ≤ b.val) := by
    refine ⟨Sum.inl_injective,fun _ => mem_univ _,fun j => ⟨rfl,le_rfl⟩,?_⟩
    exact fun a b le e => le_antisymm (Fin.le_def.mpr le) e.2
  simpa only [Fintype.card_fin] using h.le_width (p := cost)

end Mettapedia.Combinatorics.WitnessRigidity.TaggedChain
