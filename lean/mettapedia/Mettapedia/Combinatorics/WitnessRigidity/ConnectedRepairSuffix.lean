import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairAlign
import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairFocus

/-!
# Fix two leading clocks and align the finer suffix
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
variable {a c e : ℤ}


def room (a c e : ℤ) := (c-2*a).natAbs + (e-2*c).natAbs ≤ 1

theorem suffix_cost (h : room a c (x 0)) (hx : fine n x) :
    bill (n+2) (node a c 0 x) ≤ n+1 := by
  rw [node_bill,add_zero]
  have hh := hx.bound
  unfold room at h
  omega

theorem install (h : Fixed n x y) (ha : room a c (x 0)) :
    Path (n+2) (n+1) (node a c 0 x) (node a c 0 y) := by
  obtain ⟨hl,hr,he,i,hi,hu,ht⟩ := h
  have hh : room a c (y 0) := he ▸ ha
  refine one (suffix_cost ha hl) (suffix_cost hh hr) ⟨i+2,by omega,?_,?_⟩
  · simpa [node] using hu
  rintro (_|_|j) hj hji
  · rfl
  · rfl
  rw [node,node,ht j (by omega) (by omega)]

theorem suffix (h : Smooth n x y) (ha : room a c (x 0)) :
    Path (n+2) (n+1) (node a c 0 x) (node a c 0 y) ∧ room a c (y 0) := by
  induction h with
  | single h => exact ⟨install h ha,h.2.2.1 ▸ ha⟩
  | tail _ h ih => exact ⟨ih.1.trans (install h ih.2),h.2.2.1 ▸ ih.2⟩

theorem align (hh : bill 2 x ≤ 1) (hx : After (n+2) x) :
    Path (n+2) (n+1) x (node (x 0) (x 1) (x 2) 0) := by
  let y : Clock := fun i => x (i+2)
  have he : x = node (x 0) (x 1) 0 y := by
    funext j
    rcases j with _|_|j <;> simp [node,y]
  have ha : room (x 0) (x 1) (y 0) := by
    rw [bill_next,bill_next,bill_zero,zero_add] at hh
    exact hh
  have hf : fine n y := fun i hi => hx (i+2) (by omega) (by omega)
  have hh' : node (x 0) (x 1) 0 (line (y 0)) = node (x 0) (x 1) (x 2) 0 := by
    funext j
    rcases j with _|_|j <;> simp [node,line,y]
  have ht := (suffix (straight hf) ha).1
  rwa [← he,hh'] at ht

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
