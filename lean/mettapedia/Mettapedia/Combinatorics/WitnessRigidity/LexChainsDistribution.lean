import Mettapedia.Combinatorics.WitnessRigidity.LexChainsBoolean
import Mettapedia.Combinatorics.WitnessRigidity.LexChainsCapacity
import Mathlib.Data.Fintype.Prod

/-!
# Rank multiplicities for lexicographic products

The extra factor in the volume counts distinct prefixes with a fixed
rank. A product multiplies these factors before clipping.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LexChains
open Finset
open scoped Classical

variable {X Y A B : Type*} {I J : Type} {g : ℕ}

variable [LinearOrder A] [LinearOrder B]
  [Fintype X] [Fintype Y] (r : X → A) (s : Y → B)

theorem product_level (a : A) (b : B) :
    (level (ranks r s) (toLex (a,b))).card = (level r a).card * (level s b).card := by
  rw [← card_product]
  apply card_bij (fun z _ => ofLex z)
  · intro z hz
    have e := (mem_filter.mp hz).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, congrArg (fun t => (ofLex t).1) e⟩,
      mem_filter.mpr ⟨mem_univ _, congrArg (fun t => (ofLex t).2) e⟩⟩
  · exact fun _ _ _ _ eq => ofLex.injective eq
  · rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    refine ⟨toLex (x,y), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    exact congrArg toLex (Prod.ext (mem_filter.mp hx).2 (mem_filter.mp hy).2)

theorem product_volume [Fintype A] [Fintype B] (g d : ℕ) :
    volume (ranks r s) g d = ∑ a, volume s g (d * (level r a).card) := by
  unfold volume
  rw [← Equiv.sum_comp (toLex : A × B ≃ A ×ₗ B), Fintype.sum_prod_type]
  simp only [product_level, Nat.mul_assoc]

/-- A profile of all outputs, indexed by a linearly ordered list of ranks. -/
structure Table where
  X : Type
  A : Type
  [ox : PartialOrder X]
  [oa : LinearOrder A]
  [fx : Fintype X]
  [fa : Fintype A]
  map : X → A
  regular : System map

attribute [instance] Table.ox Table.oa Table.fx Table.fa

def Table.blank : Table where
  X := Unit
  A := Unit
  map := id
  regular := identity

def Table.pair (p q : Table) : Table where
  X := p.X ×ₗ q.X
  A := p.A ×ₗ q.A
  map := ranks p.map q.map
  regular := p.regular.product q.regular

def Table.bits (m : ℕ) : Table where
  X := BalancedChains.Cube m
  A := Fin (m+1)
  map := weight
  regular := boolean m

def table : List ℕ → Table
  | [] => Table.blank
  | m::a => (Table.bits m).pair (table a)

def total : List ℕ → ℕ → ℕ → ℕ
  | [], g, d => min g d
  | m::a, g, d => ∑ j : Fin (m+1), total a g (d * m.choose j.val)

theorem table_volume (a : List ℕ) (g d : ℕ) :
    volume (table a).map g d = total a g d := by
  induction a generalizing d with
  | nil =>
    change volume (id : Unit → Unit) g d = min g d
    simp [volume, level]
  | cons m a ih =>
    rw [table, total]
    change volume (ranks (weight (m := m)) (table a).map) g d = _
    rw [product_volume]
    simp only [weight_level, ih]

end Mettapedia.Combinatorics.WitnessRigidity.LexChains
