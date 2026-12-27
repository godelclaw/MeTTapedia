import Mettapedia.Combinatorics.WitnessRigidity.ProofPullbackExact

/-!
# Pullback for one-hot colour constraints with different source clauses per edge
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open Finset Mettapedia.Combinatorics.WitnessRigidity.Comparison
open scoped Classical

variable {X Y I : Type*}

noncomputable section

variable {V C : Type*} {m n : ℕ}

inductive Colouring (E : V → V → Prop) (C : Type*) : Conditions (V × C) where
  | total (v : V) : Colouring E C (fun z => ∃ a, z (v,a) = true)
  | unique (v : V) (a b : C) (h : a ≠ b) :
      Colouring E C (fun z => ¬(z (v,a) = true ∧ z (v,b) = true))
  | edge (u v : V) (h : E u v) (a : C) :
      Colouring E C (fun z => ¬(z (u,a) = true ∧ z (v,a) = true))
  | valid (g : Cube (V × C) → Prop) (h : ∀ z, g z) : Colouring E C g

def proper (E : V → V → Prop) (c : V → C) := ∀ u v, E u v → c u ≠ c v

def licences (F : Source X Y m) (E : V → V → Prop) (c : X → Y → V → C) :=
  ∀ u v, E u v → ∃ i, ∀ x y, F i x y → c x y u ≠ c x y v

def byVertex (c : X → Y → V → C) := ∀ v, oneParty (fun x y => c x y v)

variable {E : V → V → Prop} {F : Source X Y m} {c : X → Y → V → C}

theorem weakened_graph (nonempty : 0 < m) (ok : licences F E c) :
    weakened F (indicators c) (Colouring E C) := by
  intro g h
  let i : Fin m := ⟨0,nonempty⟩
  cases h with
  | total v =>
    exact ⟨i,fun x y _ => ⟨c x y v,by simp [indicators]⟩⟩
  | unique v a b n =>
    refine ⟨i,fun x y _ => ?_⟩
    simp only [indicators,decide_eq_true_eq]
    exact fun ⟨u,v⟩ => n (u.symm.trans v)
  | edge u v adj a =>
    obtain ⟨j,hj⟩ := ok _ _ adj
    refine ⟨j,fun x y f => ?_⟩
    simp only [indicators,decide_eq_true_eq]
    exact fun ⟨s,t⟩ => hj x y f (s.trans t.symm)
  | valid g h => exact ⟨i,fun _ _ _ => h _⟩

theorem graph [Fintype X] (nonempty : 0 < m) (source : ∀ i, single (F i))
    (ok : licences F E c) (obs : byVertex c) {D : ℕ → Line (V × C)}
    (proof : Refutes (Colouring E C) n D) :
    RCC F (m+n) (attach F (indicators c) D) :=
  by_bits source (weakened_graph nonempty ok) (indicators_iff.mpr obs) proof

theorem graph_bound [Fintype X] (nonempty : 0 < m) (source : ∀ i, single (F i))
    (ok : licences F E c) (obs : byVertex c) {b : ℕ} (lb : lower F b)
    {D : ℕ → Line (V × C)} (proof : Refutes (Colouring E C) n D) :
    b-m ≤ n := by
  have := lb _ _ (graph nonempty source ok obs proof)
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
