import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Exterior components pair their ends

In an exterior of maximum degree two, every component meeting the
boundary in a leaf has exactly two leaves. We count degrees on that
component alone. Components not meeting the boundary need no choices.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {A : SimpleGraph V} [DecidableRel A.Adj]

private theorem two (c : A.Connected) (cap : ∀ i, A.degree i ≤ 2)
    (x : V) (leaf : A.degree x = 1) :
    (Finset.univ.filter fun i => A.degree i = 1).card = 2 := by
  classical
  obtain ⟨y,e⟩ := (A.mem_support (v := x)).mp ((A.degree_pos_iff_mem_support x).mp (by omega))
  let : Nontrivial V := ⟨x,y,e.ne⟩
  have pos (i : V) := c.preconnected.degree_pos_of_nontrivial i
  have atV (i : V) : A.degree i + (if A.degree i = 1 then 1 else 0) = 2 := by
    have := cap i
    have := pos i
    split <;> omega
  have bound := c.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← A.edgeFinset_card] at bound
  have p := Finset.card_pos.mpr
    (show (Finset.univ.filter fun i => A.degree i = 1).Nonempty from
      ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,leaf⟩⟩)
  have s := Finset.sum_congr (rfl : Finset.univ = (Finset.univ : Finset V)) (fun i _ => atV i)
  rw [Finset.sum_add_distrib, A.sum_degrees_eq_twice_card_edges,
    ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    smul_eq_mul,smul_eq_mul] at s
  omega

theorem other_leaf (cap : ∀ i, A.degree i ≤ 2) {x : V} (leaf : A.degree x = 1) :
    ∃! y, y ≠ x ∧ A.degree y = 1 ∧ A.Reachable x y := by
  classical
  let C := A.connectedComponentMk x
  let u : C := ⟨x,rfl⟩
  have deg (i : C) : C.toSimpleGraph.degree i = A.degree i.val := by
    have t := degree_induce_of_neighborSet_subset (G := A) (s := C.supp) (v := i)
      (fun _ e => C.mem_supp_of_adj_mem_supp i.property e)
    refine Eq.trans ?_ t
    exact congrArg (@degree _ C.toSimpleGraph i) (Subsingleton.elim _ _)
  have h := two C.connected_toSimpleGraph (fun i => (deg i).trans_le (cap i)) u
    ((deg u).trans leaf)
  let S := Finset.univ.filter fun i : C => C.toSimpleGraph.degree i = 1
  have mem (i : C) : i ∈ S ↔ A.degree i.val = 1 := by simp [S,deg]
  have size : (S.erase u).card = 1 := by
    rw [Finset.card_erase_of_mem ((mem u).mpr leaf)]
    exact congrArg (· - 1) h
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp size
  have only (i : C) : i.val ≠ x ∧ A.degree i.val = 1 ↔ i = w := by
    rw [← Finset.mem_singleton (a := w) (b := i),← hw,Finset.mem_erase,mem]
    exact and_congr_left' (not_congr (show i.val = x ↔ i = u from
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩))
  obtain ⟨ne,d⟩ := (only w).mpr rfl
  refine ⟨w.val,⟨ne,d,C.reachable_of_mem_supp u.property w.property⟩,?_⟩
  rintro y ⟨n,k,t⟩
  exact congrArg Subtype.val ((only ⟨y,ConnectedComponent.sound t.symm⟩).mp ⟨n,k⟩)

end
end FourColor.Augment.Local.Cap
