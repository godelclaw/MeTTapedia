import Mettapedia.Combinatorics.WitnessRigidity.LayerTransportSharp

/-!
# All cells are pairs or triples
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw
open scoped Classical


variable {n : ℕ}

def cell {Z : Type*} (f : World n → Z) (z : Z) := univ.filter (fun x => f x = z)

theorem shift_cells (i : Fin 3) (z : Level n × Fin 3) :
    (cell (shift i) z).card = 2 := by
  obtain ⟨l,x⟩ := z
  have he : cell (shift i) (l,x) = {(l,false,x-i),(l,true,x)} := by
    ext ⟨k,b,t⟩
    cases b <;> simp [cell,shift,eq_sub_iff_add_eq]
  rw [he]
  simp

theorem link_cells (x : World n) :
    (cell link (link x)).card = 2 ∨ (cell link (link x)).card = 3 := by
  generalize he : link x = z
  rcases z with ⟨i,b⟩ | ⟨l,t⟩
  · have hh : cell link (.inl (i,b)) =
        {(i.castSucc,b,0),(i.castSucc,b,1),(i.succ,!b,2)} := by
      ext z
      simp only [cell,mem_filter,mem_univ,true_and,link_cell,mem_insert,mem_singleton]
    right
    rw [hh]
    simp
  have ht := ((end_cell l t x).mp he).1
  have hh : cell link (.inr (l,t)) = {(l,false,t),(l,true,t)} := by
    ext ⟨u,b,v⟩
    cases b <;> simp only [cell,mem_filter,mem_univ,true_and,end_cell,ht,mem_insert,
      mem_singleton,Prod.mk.injEq] <;> simp
  left
  rw [hh]
  simp

theorem cells (x : World n) (i : Fin 3) :
    (cell (read n i) (read n i x)).card = 2 ∨ (cell (read n i) (read n i x)).card = 3 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by revert i; decide) with rfl|rfl|rfl
  · exact Or.inl (shift_cells 1 _)
  · exact Or.inl (shift_cells 2 _)
  exact link_cells x

end Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
