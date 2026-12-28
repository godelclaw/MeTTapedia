import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsSwitch

/-!
# An injection for a collision of two prescribed ports
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad SkipProgram
open scoped Classical

variable {V A : Type*}

noncomputable section


variable [Fintype V] {σ : Wiring V} {U : Finset (Vertex V)} {s k : ℕ}
variable {a b : Slot V}

def hitsSame (a b : Slot V) :=
  univ.filter fun σ : Wiring V => a ≠ b ∧ (σ a).1 = (σ b).1

def encode (a : Slot V) (p : Wiring V × Slot V) : Wiring V × Port :=
  ((exchange a p).1,(p.1 a).2)

def domain (a b : Slot V) :=
  hitsSame a b ×ˢ (univ.erase b)

omit [Fintype V] in
theorem unchanged {p : Wiring V × Slot V} (ha : a ≠ b) (hb : p.2 ≠ b) :
    (encode a p).1 b = p.1 b := by
  change (p.1 * Equiv.swap a p.2) b = p.1 b
  rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem decode {p : Wiring V × Slot V} (h : p ∈ domain a b) :
    (((encode a p).1 b).1,(encode a p).2) = p.1 a := by
  obtain ⟨hl,hr⟩ := mem_product.mp h
  obtain ⟨ha,he⟩ := (mem_filter.mp hl).2
  rw [unchanged ha (mem_erase.mp hr).1,← he]
  rfl

theorem injective_on (a b : Slot V) : Set.InjOn (encode a) (domain a b) := by
  intro p hp q hq he
  apply exchange_injective a
  have hu := congrArg Prod.fst he
  refine Prod.ext hu ?_
  change p.1 a = q.1 a
  rw [← decode hp,← decode hq,he]

theorem hit_count (a b : Slot V) :
    (hitsSame a b).card * Fintype.card V ≤ Fintype.card (Wiring V) * 2 := by
  have hh : (domain a b).card ≤ Fintype.card (Wiring V × Port) := by
    rw [← card_univ]
    exact card_le_card_of_injOn _ (fun _ _ => mem_univ _) (injective_on a b)
  rw [domain,card_product,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_prod,Fintype.card_prod,Fintype.card_fin] at hh
  have hp := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨a.1⟩)
  have he := Nat.mul_le_mul_left (hitsSame a b).card
    (show Fintype.card V * 50 ≤ Fintype.card V * 100 - 1 by omega)
  rw [← Nat.mul_assoc] at he
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
