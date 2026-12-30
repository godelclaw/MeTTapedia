import Mettapedia.Combinatorics.WitnessRigidity.FiberMonitorLabels

/-!
# Finite commutative sums give small residual menus
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
open Finset CrossRead SkipProgram ResidualMemory
open scoped Classical

noncomputable section


variable {I Q A : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {M : Machine I Q} {q l b r : ℕ} {f g : Test I}

variable {B : Type} {v : I → B} {U V : Finset I} {x y : Bits I} {i : I} {a : B}

variable [AddCommMonoid B]

def tally (v : I → B) (U : Finset I) (x : Bits I) :=
  ∑ i ∈ U, if x i then v i else 0

def test (v : I → B) (P : B → Prop) : Test I := fun x => P (tally v univ x)

def cell (v : I → B) (a : B) : Test I := test v (· = a)

omit [Fintype I] in
theorem tally_congr (v : I → B) (h : ∀ i ∈ U, x i = y i) : tally v U x = tally v U y :=
  sum_congr rfl fun i hi => by rw [h i hi]

omit [Fintype I] in
theorem tally_add (v : I → B) (x : Bits I) (h : Disjoint U V) :
    tally v (U ∪ V) x = tally v U x + tally v V x := sum_union h

theorem tally_total (v : I → B) (x : Bits I) (U : Finset I) :
    tally v univ x = tally v Uᶜ x + tally v U x := by
  rw [← tally_add _ _ disjoint_compl_left,show Uᶜ ∪ U = univ by ext i; simp [or_comm,em]]

theorem section_test (v : I → B) (P : B → Prop) (U : Finset I) (x : Bits I) :
    sectionAt (test v P) U x = fun y => P (tally v Uᶜ x + tally v U y) := by
  funext y
  unfold sectionAt test
  rw [tally_total v _ U]
  congr 2
  · exact tally_congr _ fun i hi => ite_eq_right (mem_compl.mp hi)
  exact tally_congr _ fun i hi => ite_eq_left hi

theorem prefix_bound (v : I → B) (P : B → Prop) (U : Finset I) :
    (menu (test v P) U).card ≤ (univ.image (tally v Uᶜ)).card := by
  let eval (a : B) : Test I := fun y => P (a + tally v U y)
  suffices hh : menu (test v P) U ⊆ (univ.image (tally v Uᶜ)).image eval from
    (card_le_card hh).trans card_image_le
  intro f hf
  obtain ⟨x,rfl⟩ := mem_menu.mp hf
  rw [section_test]
  exact mem_image_of_mem eval (mem_image_of_mem _ (mem_univ x))

theorem test_width [Fintype B] (v : I → B) (P : B → Prop) :
    Width (test v P) (Fintype.card B) :=
  fun U => (prefix_bound v P U).trans (card_le_univ _)

theorem cell_width [Fintype B] (v : I → B) (a : B) :
    Width (cell v a) (Fintype.card B) := test_width v _
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
