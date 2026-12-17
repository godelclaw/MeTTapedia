import Mettapedia.Combinatorics.WitnessRigidity.TriadFlatten
import Mettapedia.Combinatorics.WitnessRigidity.TriadCharge

/-!
# The independent case costs at most three sites
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

open PairShift
variable {I Y Z : Type*} [DecidableEq I] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {q : Point I Z → Y} {L : I → F → F → Z}
variable {E : Z}

omit [Module F Z] [AddCommGroup Z] in
theorem letter {i : I} {a b : F} (x : a ≠ 0) (y : b = 0 ∨ b = 1) :
    (block L i).mem (atSite L i a b) := by
  rcases (show ∀ x : F, x ≠ 0 → x = 1 ∨ x = -1 by decide) a x with rfl|rfl <;>
    rcases y with rfl|rfl <;> simp [block,Four.mem]

def alter (L : I → F → F → Z) (E : Z) (a : I → Point I Z → F) (i : I) (x y : F) :=
  L i x y + a i (atSite L i x y) • E

theorem altered {a : I → Point I Z → F} {i : I} {x : Point I Z}
    (p : (block (alter L E a) i).mem x) :
    ∃ u, (block L i).mem u ∧ x = u + a i u • vertical I Z E := by
  obtain ⟨b,c,f,g,rfl⟩ := member p
  refine ⟨_,letter f g,?_⟩
  simp [alter,atSite,vertical,Prod.smul_mk,Prod.mk_add_mk]

variable [Fintype I] [Module.Finite F Y] [Module.Finite F Z]
  {V : Type*} [AddCommGroup V] [Module F V]

theorem star_case (d : Reader q (vertical I Z E) V)
    (sound : ∀ p, q p = 0 → Valid p.1 p.2.1)
    (r : Pairs q (vertical I Z E) (fun i => (block L i).mem))
    (D : Finset I) (p : Star d (fun i x => i ∉ D ∧ (block L i).mem x)) :
    Fintype.card I ≤ finrank F Z + #D + 3 := by
  obtain ⟨C,c,a,sz,e,u,v⟩ := flatten d ⟨fun i x h => r.ok i x h.2,
    fun i j ne x h y k => r.pair i j ne x h.2 y k.2⟩ p
  let g := move q (c • vertical I Z E)
  have gs (x : Point I Z) (t : g x = 0) : Valid x.1 x.2.1 := by
    simpa [vertical] using sound _ t
  have zero : g 0 = 0 := by simpa [g,move]
  have ok (i : I) (hi : i ∉ D ∪ C) (x : Point I Z) (t : (block (alter L E a) i).mem x) :
      g x = 0 := by
    obtain ⟨w,b,rfl⟩ := altered t
    exact u i (notMem_union.mp hi).2 w ⟨(notMem_union.mp hi).1,b⟩
  have live : Fintype.card I ≤ finrank F Z + finrank F (⊥ : Submodule F Y) * 4 + #(D ∪ C) := by
    apply charge (move_quad d.quad _) zero gs (D ∪ C) ⊥ ok
    intro i hi j hj ne x t y s
    rw [Submodule.mem_bot]
    apply (adjacent zero (ok _ hi _ t) (ok _ hj _ s)).mp
    obtain ⟨k,b,rfl⟩ := altered t
    obtain ⟨l,m,rfl⟩ := altered s
    obtain ⟨x₁,x₂⟩ := notMem_union.mp hi
    obtain ⟨y₁,y₂⟩ := notMem_union.mp hj
    exact v i x₂ j y₂ ne k ⟨x₁,b⟩ l ⟨y₁,m⟩
  rw [finrank_bot] at live
  have := card_union_le D C
  omega

theorem tall_case (d : Reader q (vertical I Z E) V)
    (sound : ∀ p, q p = 0 → Valid p.1 p.2.1)
    (r : Family q (vertical I Z E) (fun i => (block L i).mem))
    (p : Tall d.axis (fun i => (block L i).mem)) :
    Fintype.card I ≤ finrank F Z + 3 := by
  have p' : Star d (fun i x => i ∉ (∅ : Finset I) ∧ (block L i).mem x) := by
    simpa using r.star d p
  simpa using star_case d sound r.toPairs ∅ p'

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
