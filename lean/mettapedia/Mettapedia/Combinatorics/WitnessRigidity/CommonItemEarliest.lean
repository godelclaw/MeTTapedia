import Mettapedia.Combinatorics.WitnessRigidity.CommonItemPriority
import Mettapedia.Combinatorics.WitnessRigidity.CommonItemLower

/-!
# Disjoint accepting certificates for an ordered set of items
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonItem
open Finset
open scoped Classical

variable {I U : Type*} [Fintype I] [LinearOrder I] [Fintype U] [LinearOrder U]

abbrev Ticket (I U : Type*) [LinearOrder U] := Σ b : U, {a : U // a < b} → I

def valid (j : Ticket I U) (i : I) (x : Letter U) :=
  x j.1 = true ∧ ∀ a, check (j.2 a) i (x a.val)

omit [Fintype I] [Fintype U] in
theorem earliest (x : Input I U) (j : Ticket I U) (pass : On valid j x)
    {b : U} (ok : ∀ i, x i b = true) : j.1 ≤ b := by
  by_contra! h
  let a : {a : U // a < j.1} := ⟨b,h⟩
  let i := j.2 a
  have e : x i b = false := ((pass i).2 a).1 rfl
  simp [ok] at e

theorem hit_partition : Tiles hit (univ : Finset I) (univ : Finset (Ticket I U)) valid := by
  constructor
  · constructor
    intro x _
    constructor
    · rintro ⟨b,hb⟩
      let F := univ.filter fun a => ∀ i, x i a = true
      have n : F.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
      let c := F.min' n
      have h : ∀ a : {a // a < c}, ¬ ∀ i, x i a.val = true := by
        intro a ha
        exact (not_le_of_gt a.property) (min'_le F a.val (mem_filter.mpr ⟨mem_univ _,ha⟩))
      choose f hf using fun a => (first (fun i => x i a.val)).mp (h a)
      exact ⟨⟨c,f⟩,mem_univ _,fun i => ⟨(mem_filter.mp (min'_mem _ n)).2 i,fun a => hf a i⟩⟩
    rintro ⟨j,_,hj⟩
    exact ⟨j.1,fun i => (hj i).1⟩
  intro x _ j _ k _ a b
  have e := le_antisymm (earliest x j a (fun i => (b i).1))
    (earliest x k b (fun i => (a i).1))
  obtain ⟨u,f⟩ := j
  obtain ⟨v,g⟩ := k
  change u = v at e
  subst v
  have fg : f = g := by
    funext l
    exact only (v := fun i => x i l.val) (fun i => (a i).2 l) (fun i => (b i).2 l)
  rw [fg]

omit [LinearOrder I] in
theorem tickets : Fintype.card (Ticket I U) =
    ∑ b : U, Fintype.card I ^ Fintype.card {a // a < b} := by
  simp [Ticket,Fintype.card_sigma]

omit [LinearOrder I] in
theorem two_tickets : Fintype.card (Ticket I Bool) = Fintype.card I + 1 := by
  rw [tickets,Fintype.sum_bool]
  rw [show Fintype.card {a : Bool // a < true} = 1 by decide,
    show Fintype.card {a : Bool // a < false} = 0 by decide]
  simp

end Mettapedia.Combinatorics.WitnessRigidity.CommonItem
