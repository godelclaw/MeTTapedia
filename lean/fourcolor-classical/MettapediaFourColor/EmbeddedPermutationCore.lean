import MettapediaFourColor.PermutationFirstReturnSupported
import Mettapedia.GraphTheory.FourColor.GoertzelV24MapEulerBound
import Mathlib.Logic.Equiv.Fintype

/-!
# Exact face transport for a selected embedded core

Suppressing unmarked vertex arcs commutes with attaching the selected
edges. Same-face assertions are transported on literal marked darts.
No assertion about the exterior is inferred from an abstract drawing.
-/

namespace FourColor.EmbeddedPermutationCore

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24MapEulerBound GoertzelV24WordReachability
open GoertzelV24OrderedCutFaceReturnProfile
open GoertzelV24SeamFaceArc GoertzelV24BoundaryFaceReturnProfile
open PermutationFirstReturnRestriction

noncomputable section
attribute [local instance] Classical.propDecidable

variable {A D : Type*} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

def mapEdges (e : A ↪ D) (edges : List (A × A)) : List (D × D) :=
  edges.map fun p => (e p.1,e p.2)

theorem product_image (e : A ↪ D) (edges : List (A × A)) (x : A) :
    swapProduct (mapEdges e edges) (e x) = e (swapProduct edges x) := by
  induction edges with
  | nil => rfl
  | cons pair tail ih =>
    simp only [mapEdges,List.map_cons,swapProduct_cons,Perm.mul_apply] at ih ⊢
    rw [ih,← e.injective.map_swap]

theorem product_outside (e : A ↪ D) (edges : List (A × A))
    (x : D) (outside : x ∉ Set.range e) :
    swapProduct (mapEdges e edges) x = x := by
  induction edges with
  | nil => rfl
  | cons pair tail ih =>
    simp only [mapEdges,List.map_cons,swapProduct_cons,Perm.mul_apply] at ih ⊢
    rw [ih,swap_apply_of_ne_of_ne
      (fun h => outside ⟨pair.1,h.symm⟩) (fun h => outside ⟨pair.2,h.symm⟩)]

theorem product_preserves (e : A ↪ D) (edges : List (A × A)) (x : D) :
    swapProduct (mapEdges e edges) x ∈ Set.range e ↔ x ∈ Set.range e := by
  constructor
  · intro inside
    by_contra outside
    rw [product_outside e edges x outside] at inside
    exact outside inside
  · rintro ⟨i,rfl⟩
    rw [product_image]
    exact Set.mem_range_self _

def returnCode (p : Perm D) (e : A ↪ D) : Perm A :=
  e.toEquivRange.symm.permCongr (nextHitPerm p (fun x => x ∈ Set.range e))

theorem returnCode_apply (p : Perm D) (e : A ↪ D) (i : A) :
    e (returnCode p e i) = (nextHitPerm p (fun x => x ∈ Set.range e) (e.toEquivRange i)).val := by
  exact congrArg Subtype.val
    (e.toEquivRange.apply_symm_apply (nextHitPerm p (fun x => x ∈ Set.range e) (e.toEquivRange i)))

theorem returnCode_sameCycle (p : Perm D) (e : A ↪ D) (i j : A) :
    (returnCode p e).SameCycle i j ↔ p.SameCycle (e i) (e j) := by
  have congruence := permCongr_sameCycle_iff e.toEquivRange.symm
    (nextHitPerm p (fun x => x ∈ Set.range e)) (e.toEquivRange i) (e.toEquivRange j)
  simp only [Equiv.symm_apply_apply] at congruence
  exact congruence.trans (nextHitPerm_sameCycle_iff p (fun x => x ∈ Set.range e) _ _)

theorem returnCode_edges (p : Perm D) (e : A ↪ D) (edges : List (A × A)) :
    returnCode (p * swapProduct (mapEdges e edges)) e =
      returnCode p e * swapProduct edges := by
  apply Equiv.ext
  intro i
  apply e.injective
  rw [returnCode_apply]
  rw [PermutationFirstReturnSupported.nextHit_mul p _ (fun x => x ∈ Set.range e)
    (product_preserves e edges) (product_outside e edges)]
  have point : (swapProduct (mapEdges e edges)).subtypePerm (product_preserves e edges)
      (e.toEquivRange i) = e.toEquivRange (swapProduct edges i) := by
    apply Subtype.ext
    exact product_image e edges i
  rw [Perm.mul_apply,point]
  exact (returnCode_apply p e (swapProduct edges i)).symm

theorem returnCode_step (p : Perm D) (e : A ↪ D) (i j : A)
    (step : p (e i) = e j) : returnCode p e i = j := by
  apply e.injective
  rw [returnCode_apply,nextHit_apply_of_step p (fun x => x ∈ Set.range e) _
    (by rw [Function.Embedding.toEquivRange_apply,step]; exact Set.mem_range_self _)]
  exact step

/-- If exactly two marks lie on an actual vertex cycle, their first-return
successor is forced. No bound on the unmarked arc is required. -/
theorem returnCode_two (p : Perm D) (e : A ↪ D) (i j : A) (distinct : i ≠ j)
    (connected : p.SameCycle (e i) (e j))
    (only : ∀ k, p.SameCycle (e i) (e k) → k = i ∨ k = j) :
    returnCode p e i = j := by
  have step : (returnCode p e).SameCycle i (returnCode p e i) := ⟨1,by simp⟩
  rcases only _ ((returnCode_sameCycle p e _ _).mp step) with fixed | done
  · exact False.elim (distinct
      (((returnCode_sameCycle p e i j).mpr connected).eq_of_left fixed))
  · exact done

/-- A core edge test detects the same two face orbits in the surrounding
map. The exact first-return rotation is the only geometric interface. -/
theorem faces_iff (p : Perm D) (e : A ↪ D) (r : Perm A)
    (rotation : returnCode p e = r) (edges : List (A × A)) (i j : A) :
    (p * swapProduct (mapEdges e edges)).SameCycle (e i) (e j) ↔
      (r * swapProduct edges).SameCycle i j := by
  rw [← returnCode_sameCycle,returnCode_edges,rotation]

theorem sameCycle_image (p : Perm D) (e : A ↪ D) (r : Perm A)
    (step : ∀ i, p (e i) = e (r i)) {i j : A} (same : r.SameCycle i j) :
    p.SameCycle (e i) (e j) := by
  obtain ⟨n,eq⟩ := same.exists_nat_pow_eq
  have powers (n : ℕ) : (p^n) (e i) = e ((r^n) i) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Perm.mul_apply,ih,step,pow_succ',Perm.mul_apply]
  have reached := powers n
  rw [eq] at reached
  exact ⟨n,by simpa using reached⟩

/-- Every core generator lifts to a genuine ambient rotation arc or one
of the selected actual edges. -/
theorem reachable_image (p : Perm D) (e : A ↪ D) (r : Perm A)
    (rotation : returnCode p e = r) (edges : List (A × A))
    {i j : A} (path : WordReachable (r :: swapGenerators edges) i j) :
    WordReachable (p :: swapGenerators (mapEdges e edges)) (e i) (e j) := by
  induction path with
  | refl => exact .refl _ _
  | @tail j k _ step ih =>
    obtain ⟨g,hg,rfl⟩ := step
    apply ih.trans
    rcases List.mem_cons.mp hg with eq | member
    · subst g
      have cycle : p.SameCycle (e j) (e (r j)) := by
        apply (returnCode_sameCycle p e j (r j)).mp
        rw [rotation]
        exact ⟨1,by simp⟩
      obtain ⟨n,reached⟩ := cycle.exists_nat_pow_eq
      rw [← reached]
      exact wordReachable_pow List.mem_cons_self _ n
    · obtain ⟨pair,hpair,rfl⟩ := List.mem_map.mp member
      have edgeMember : swap (e pair.1) (e pair.2) ∈
          p :: swapGenerators (mapEdges e edges) := by
        apply List.mem_cons_of_mem
        exact List.mem_map.mpr ⟨(e pair.1,e pair.2),List.mem_map.mpr ⟨pair,hpair,rfl⟩,rfl⟩
      rw [e.injective.map_swap]
      exact wordReachable_step edgeMember _

theorem edge_reachable (r : Perm A) (edges : List (A × A))
    (pair : A × A) (member : pair ∈ edges) :
    WordReachable (r :: swapGenerators edges) pair.1 pair.2 := by
  have included : swap pair.1 pair.2 ∈ r :: swapGenerators edges :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨pair,member,rfl⟩)
  simpa only [swap_apply_left] using wordReachable_step included pair.1

end
end FourColor.EmbeddedPermutationCore
