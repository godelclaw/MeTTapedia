import Mettapedia.Combinatorics.WitnessRigidity.RootPackingSystem

/-!
# Changing one part of a rooted packing
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RootPacking
open Finset
open scoped Classical

variable {X I : Type*}

noncomputable section

def Free (P : Parts I X) (x : X) := ∀ i, x ∉ P i

def Increases (t : I → ℕ) (i : I) := Function.update t i (t i + 1)

structure Pack (G : System I X) (t : I → ℕ) (P : Parts I X) : Prop where
  ok : ∀ i, G.ok i (P i)
  sep : ∀ ⦃i j x⦄, x ∈ P i → x ∈ P j → i = j
  size : ∀ i, (P i).card = t i

variable {G : System I X} {P A K : Parts I X} {i j r : I} {S T : Finset X} {a b : X}
    {t : I → ℕ} {R : X → X → Prop}

theorem Pack.change (p : Pack G t P) (ha : Free P a)
    (hs : G.ok i S) (he : S ⊆ insert a (P i)) :
    Pack G (Function.update t i S.card) (Function.update P i S) := by
  have keep : ∀ j x, x ∈ Function.update P i S j → x = a ∨ x ∈ P j := by
    intro j x hx
    by_cases h : j = i
    · subst j
      rw [Function.update_self] at hx
      exact mem_insert.mp (he hx)
    · exact .inr (by simpa [Function.update_of_ne h] using hx)
  have new : ∀ j, a ∈ Function.update P i S j → j = i := by
    intro j hj
    by_contra hn
    rw [Function.update_of_ne hn] at hj
    exact ha j hj
  constructor
  · intro j
    by_cases h : j = i
    · simpa [h] using hs
    · simpa [Function.update_of_ne h] using p.ok j
  · intro j k x hx hy
    by_cases h : x = a
    · subst x
      exact (new _ hx).trans (new _ hy).symm
    exact p.sep ((keep _ _ hx).resolve_left h) ((keep _ _ hy).resolve_left h)
  · intro j
    by_cases h : j = i
    · simp [h]
    · simpa [Function.update_of_ne h] using p.size j

theorem Pack.exchange (p : Pack G t P) (ha : Free P a)
    (hs : G.ok i S) (he : S ⊆ insert a (P i)) (hc : S.card = t i) :
    Pack G t (Function.update P i S) := by
  simpa only [hc,Function.update_eq_self] using p.change ha hs he

theorem Pack.grow (p : Pack G t P) (ha : Free P a) (hs : G.ok i (insert a (P i))) :
    Pack G (Increases t i) (Function.update P i (insert a (P i))) := by
  simpa only [Increases,card_insert_of_notMem (ha i),p.size] using p.change ha hs Subset.rfl

theorem Pack.release (p : Pack G t P) (hb : b ∈ P i) (hn : b ∉ S) :
    Free (Function.update P i S) b := by
  intro j hj
  by_cases h : j = i
  · exact hn (by simpa [h] using hj)
  rw [Function.update_of_ne h] at hj
  exact h (p.sep hj hb)

theorem Pack.card [Fintype I] (p : Pack G t P) :
    (univ.biUnion P).card = ∑ i, t i := by
  rw [card_biUnion]
  · simp_rw [p.size]
  intro i _ j _ hn
  exact disjoint_left.mpr fun _ hi hj => hn (p.sep hi hj)

end

end Mettapedia.Combinatorics.WitnessRigidity.RootPacking
