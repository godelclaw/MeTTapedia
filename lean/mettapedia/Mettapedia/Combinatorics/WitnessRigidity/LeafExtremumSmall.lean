import Mettapedia.Combinatorics.WitnessRigidity.LeafExtremumExamples

/-!
# The two exceptions outside characteristic two
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LeafExtremum
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth MarkedVolume Priced TaggedWitness TwoPrice MenuForce
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

variable {n : ℕ}

theorem right_pos (g : Model n) (pos : 0 < n) : 0 < Fintype.card g.V := by
  by_contra! h
  have n' := g.size
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card g.X)
  exact (Fintype.card_pos_iff.mpr ⟨g.π x⟩).not_ge h

theorem not_one (g : Model 1) : False := by
  have p := right_pos g (by decide)
  have f := leaf_lower g.marking
  have e := g.size
  omega

theorem small_cols (g : Model n) (p : 0 < Fintype.card g.V) (low : Fintype.card g.V ≤ 2) :
    3 * 2^(Fintype.card g.V-1) ≤ hits (Proper g.E) := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp p
  have root : Rooted g.E ∅ := few (by simp [Safe]) (by simpa) g.irr
  have add := plant g.sym g.irr (v := v) root (by simp)
  have b := ((MarkedWidth.binary g.sym g.irr (by decide : (2:ZMod 2) = 0)).mpr add).symm.trans_le
    (rank_columns _ (Proper g.E) (fun x y nz => ((fits_table (ZMod 2) _ x y).mp nz).1))
  simpa [capacity] using b

theorem small_bound (g : Model n) {K : Type*} [Field K] (two : (2:K) ≠ 0)
    (tiny : n = 2 ∨ n = 4) :
    8 * g.graph.count ≤ (4*n) * g.graph.cost K := by
  have p := right_pos g (by omega)
  have f := leaf_lower g.marking
  have size := g.size
  have sub := card_le_univ g.A
  have col := small_cols g p (by omega)
  rw [Model.graph,g.full,cut_cost g.sym g.irr g.marking two]
  rcases tiny with rfl | rfl
  · rw [show Fintype.card g.V = 1 by omega] at col ⊢
    rw [show g.A.card = 0 by omega]
    omega
  by_cases small : Fintype.card g.V = 1
  · rw [small] at col ⊢
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : g.A.card ≤ 1)
    omega
  rw [show Fintype.card g.V = 2 by omega] at col ⊢
  rw [show g.A.card = 0 by omega]
  omega

theorem single (g : Model n) (one : Fintype.card g.V = 1)
    (K : Type*) [Field K] (two : (2:K) ≠ 0) : g.graph.cost K = 3 := by
  rw [Model.graph,cut_cost g.sym g.irr g.marking two]
  have low := small_cols g (by omega) (by omega)
  rw [one] at low
  refine le_antisymm ?_ low
  unfold hits
  refine (card_le_univ _).trans ?_
  simp [Colour,one]

def claw : Model 4 := by
  let E := fun _ _ : Unit => False
  have sym : Std.Symm E := ⟨fun _ _ h => h⟩
  have irr : ∀ i, ¬E i i := fun _ => id
  let π := fun _ : Fin 3 => ()
  have h : Marking π univ :=
    ⟨fun i => ⟨0,Subsingleton.elim _ _⟩,fun i =>
      ⟨fun _ => ⟨0,1,Subsingleton.elim _ _,Subsingleton.elim _ _,by decide⟩,fun _ => mem_univ _⟩⟩
  have root : Rooted E univ := by
    rintro t ⟨v,hv⟩
    exact ⟨v,hv,fun _ _ e => e.elim,fun _ _ _ => id⟩
  exact ⟨Fin 3,Unit,inferInstance,inferInstance,π,univ,E,sym,irr,h,
    (marked_forest sym irr h root (fun v => ⟨v,mem_univ _,.refl⟩) ℚ).1,by simp⟩

theorem small_exact {K : Type*} [Field K] (two : (2:K) ≠ 0) (tiny : n = 2 ∨ n = 4) :
    ∃ g : Model n, 8 * g.graph.count = (4*n) * g.graph.cost K := by
  rcases tiny with rfl | rfl
  · let g : Model 2 := Fan.model 0 1
    have a : Fintype.card g.V = 1 := by simp [g,Fan.model,Fan.Right]
    have b : g.A.card = 0 := Fan.count 0 1
    exact ⟨g,by rw [single g a K two,Model.graph,g.full,a,b]; decide⟩
  have a : Fintype.card claw.V = 1 := by simp [claw]
  have b : claw.A.card = 1 := by simp [claw]
  exact ⟨claw,by rw [single claw a K two,Model.graph,claw.full,a,b]; decide⟩

end Mettapedia.Combinatorics.WitnessRigidity.LeafExtremum
