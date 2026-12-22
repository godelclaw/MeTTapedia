import Mettapedia.Combinatorics.WitnessRigidity.LocusAffine

/-!
# Row-dependent tests, including nonuniform budgets by public label
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Locus
open scoped Classical
open Finset Module
variable {I X Z : Type*} [Fintype I] [DecidableEq I]

theorem price {K : Type*} [Field K] [Fintype X] {p : X → I → K}
    {b : I → ℕ} {d : ℕ}
    (h : ∀ a : X, ∃ f ∈ space p b d, ∀ x, f x = if x = a then 1 else 0) :
    Fintype.card X ≤ cost b d := by
  choose f hf e using h
  have full : space p b d = ⊤ := by
    refine eq_top_iff.mpr (fun x _ => ?_)
    have r : x = ∑ a, x a • f a := by
      ext k
      simp [Finset.sum_apply,e]
    rw [r]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hf i))
  have v : finrank K (space p b d) ≤ cost b d := by
    unfold space
    refine le_trans (finrank_span_finset_le_card _) ?_
    let : DecidableEq (X → K) := Classical.typeDecidableEq _
    exact card_image_le
  rw [full,finrank_top,finrank_pi] at v
  exact v

abbrev F := ZMod 3

def Isolate (p : X → I → F) (z : X → Z) (x : X) (r : ℕ) :=
  ∃ L : (I → F) →ₗ[F] (Fin r → F), ∀ y, z y = z x → L (p y - p x) = 0 → y = x

variable {b : I → ℕ} {p : X → I → F} {r : ℕ}

theorem Grid.tag (g : Grid p b) (x : X) (L : (I → F) →ₗ[F] (Fin r → F))
    (ok : ∀ y, L (p y - p x) = 0 → y = x) :
    ∃ f ∈ space p b (2*r), ∀ y, f y = if y = x then 1 else 0 := by
  let v (i : Fin r) : (I → F) →ₗ[F] F := (LinearMap.proj i).comp L
  have h := g.product x v univ
  rw [card_univ,Fintype.card_fin] at h
  refine ⟨_,h,fun y => ?_⟩
  by_cases a : y = x
  · simp [a]
  rw [ite_eq_right a]
  obtain ⟨i,w⟩ := Function.ne_iff.mp (mt (ok y) a)
  exact prod_eq_zero (mem_univ i)
    ((by decide : ∀ u : F, u ≠ 0 → 1 - u^2 = 0) _ w)

variable [Fintype X] [Fintype Z] {z : X → Z}

theorem Grid.menu (g : Grid p b) (q : Z → ℕ)
    (h : ∀ x, Isolate p z x (q (z x))) :
    Fintype.card X ≤ ∑ j, cost b (2*q j) := by
  rw [← card_univ,card_eq_sum_card_fiberwise
    (show Set.MapsTo z (↑(univ : Finset X)) (↑(univ : Finset Z)) from fun _ _ => mem_univ _)]
  apply sum_le_sum
  intro j _
  rw [← Fintype.card_subtype]
  let a := fun x : {x // z x = j} => p x
  have e : Grid a b := by
    intro i u
    obtain ⟨t,l,v⟩ := g i u
    exact ⟨t,l,fun x => v x⟩
  apply price (p := a)
  intro x
  have k := h x.val
  rw [x.property] at k
  obtain ⟨L,ok⟩ := k
  exact e.tag x L (fun y t => Subtype.ext (ok _ (y.property.trans x.property.symm) t))

theorem Grid.labels (g : Grid p b) (h : ∀ x, Isolate p z x r) :
    Fintype.card X ≤ Fintype.card Z * cost b (2*r) := by
  simpa using g.menu (fun _ => r) h

end Mettapedia.Combinatorics.WitnessRigidity.Locus
