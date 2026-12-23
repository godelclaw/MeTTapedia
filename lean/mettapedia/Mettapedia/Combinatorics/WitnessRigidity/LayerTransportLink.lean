import Mettapedia.Combinatorics.WitnessRigidity.LayerTransportBase

/-!
# A third reading relates two lower slots to one upper slot
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw
open scoped Classical


variable {n : ℕ}

abbrev Label (n : ℕ) := (Fin n × Bool) ⊕ (Level n × Fin 3)

def link (z : World n) : Label n :=
  if z.2.2 = 2 then
    if h : 0 < z.1.val then .inl (⟨z.1.val-1,by omega⟩,!z.2.1)
    else .inr (z.1,z.2.2)
  else
    if h : z.1.val < n then .inl (⟨z.1.val,h⟩,z.2.1)
    else .inr (z.1,z.2.2)

theorem link_cell (i : Fin n) (b : Bool) (x : World n) :
    link x = .inl (i,b) ↔
      x = (i.castSucc,b,0) ∨ x = (i.castSucc,b,1) ∨ x = (i.succ,!b,2) := by
  rcases x with ⟨l,c,t⟩
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by revert t; decide) with rfl|rfl|rfl <;>
    cases b <;> cases c <;> simp [link] <;> split_ifs <;>
    (try simp only [Sum.inl.injEq,Prod.mk.injEq,reduceCtorEq,Fin.ext_iff,
      Fin.val_succ,Fin.val_castSucc]) <;> first | omega | grind

theorem end_cell (l : Level n) (t : Fin 3) (x : World n) :
    link x = .inr (l,t) ↔
      (if t = 2 then l.val = 0 else l.val = n) ∧ x.1 = l ∧ x.2.2 = t := by
  rcases x with ⟨u,c,v⟩
  by_cases h : u = l
  · subst u
    by_cases ht : v = t
    · subst v
      unfold link
      dsimp only
      have hz : (0 : Level n).val = 0 := rfl
      split_ifs <;> simp <;> omega
    unfold link
    dsimp only
    split_ifs <;> simp [ht]
  unfold link
  dsimp only
  split_ifs <;> simp [h]

theorem link_mass (p : World n → ℝ) (i : Fin n) (b : Bool) :
    mass p link (.inl (i,b)) =
      p (i.castSucc,b,0) + p (i.castSucc,b,1) + p (i.succ,!b,2) := by
  calc
    _ = ∑ x, ((if x = (i.castSucc,b,0) then p x else 0) +
            (if x = (i.castSucc,b,1) then p x else 0) +
            (if x = (i.succ,!b,2) then p x else 0)) := by
      apply sum_congr rfl
      intro x _
      simp only [link_cell]
      split_ifs <;> simp_all
    _ = _ := by simp [sum_add_distrib]

theorem end_mass (p : World n → ℝ) (l : Level n) (t : Fin 3) :
    mass p link (.inr (l,t)) =
      if (if t = 2 then l.val = 0 else l.val = n) then
        p (l,false,t) + p (l,true,t) else 0 := by
  simp only [mass,end_cell,Fintype.sum_prod_type,Fintype.sum_bool]
  rw [sum_eq_single l]
  · by_cases h : if t = 2 then l.val = 0 else l.val = n
    · simp only [h,↓reduceIte,true_and]
      simp [add_comm]
    simp only [h,↓reduceIte,false_and,sum_const_zero,add_zero]
  · intro l' _ h
    simp [h]
  simp

end Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
