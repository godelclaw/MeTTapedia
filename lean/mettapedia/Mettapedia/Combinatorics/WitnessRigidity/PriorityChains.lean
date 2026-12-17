import Mettapedia.Combinatorics.WitnessRigidity.PriorityQueries

/-!
# Exact amplification of chain length

Each layer is a chain. Conversely, making k consecutive
named copies of each member of a chain forces retention
of all the copies. This works over any domain and does
not require a linear representation.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {I X : Type*} [LinearOrder I] {B : I → X → Prop} {D E : Set X}
  {S T U A : Finset I} {x : X} {i j : I} {k m : ℕ}

theorem chain_iff : Chain B D S ↔ core B D 1 S = S := by
  constructor
  · intro h
    apply Subset.antisymm core_subset
    intro i hi
    obtain ⟨x,hx,b,e⟩ := h i hi
    exact mem_core.mpr ⟨x,hx,∅,by simp,hi,notMem_empty _,b,fun j hj _ u =>
      le_of_not_gt (fun l => e j hj l u)⟩
  intro h i hi
  rw [← h] at hi
  obtain ⟨x,hx,A,ha,g⟩ := mem_core.mp hi
  have eq : A = ∅ := card_eq_zero.mp (by omega)
  subst A
  exact ⟨x,hx,g.2.2.1,fun j hj l b => notMem_empty _ (g.earlier hj l b).1⟩

theorem chain_bound (h : ∀ U ⊆ S, Chain B D U → U.card ≤ m) (k : ℕ) :
    (core B D k S).card ≤ k*m := by
  induction k with
  | zero =>
    have e : core B D 0 S = ∅ := by ext; simp [mem_core]
    simp [e]
  | succ k ih =>
    have sub : core B D k S ⊆ core B D (k+1) S :=
      core_mono (Set.Subset.refl _) (by omega)
    rw [← card_sdiff_add_card_eq_card sub,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (h _ (sdiff_subset.trans core_subset) layer_chain)

/-- Lexicographic order places the copies of each name consecutively. -/
abbrev Copies (S : Finset I) (k : ℕ) := Lex (S × Fin k)

def repeated (B : I → X → Prop) (S : Finset I) (k : ℕ) (u : Copies S k) :=
  B (ofLex u).1

theorem Chain.replicate (h : Chain B D S) (k : ℕ) :
    core (repeated B S k) D k univ = univ := by
  apply eq_univ_of_forall
  intro u
  let i := (ofLex u).1
  let a := (ofLex u).2
  obtain ⟨x,hx,b,e⟩ := h i i.property
  let omitSet := (Iio a).image (fun t => toLex (i,t))
  have small : omitSet.card < k := card_image_le.trans_lt (by rw [Fin.card_Iio]; exact a.isLt)
  apply mem_core.mpr
  refine ⟨x,hx,omitSet,small,mem_univ _,?_,b,?_⟩
  · intro hu
    obtain ⟨t,ht,eq⟩ := mem_image.mp hu
    have r : t = a := congrArg (fun z : Copies S k => (ofLex z).2) eq
    exact (mem_Iio.mp ht).ne r
  intro j _ outside fail
  apply le_of_not_gt
  intro lt
  rcases Prod.Lex.lt_iff.mp lt with l|⟨eq,l⟩
  · exact e _ (ofLex j).1.property l fail
  apply outside
  refine mem_image.mpr ⟨(ofLex j).2,mem_Iio.mpr l,?_⟩
  rw [show i = (ofLex j).1 from eq.symm]
  simp

theorem Chain.forced (h : Chain B D S) (k : ℕ) {W : Finset (Copies S k)}
    (keep : Preserves (repeated B S k) D k univ W) :
    W.card = k * S.card := by
  have eq := keep.necessary
  rw [h.replicate k] at eq
  rw [Subset.antisymm (subset_univ _) eq]
  simp [Copies,mul_comm]

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
