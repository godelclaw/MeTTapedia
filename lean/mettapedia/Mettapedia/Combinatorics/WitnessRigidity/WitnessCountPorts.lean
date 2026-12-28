import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountCompare

/-!
# Exactly the original observation wires and the named witness bits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

def ports (S : Pool X) {W : Type*} [Fintype W] (C : Bank W) : Pool (X × W) :=
  S.image (fun f => f ∘ Prod.fst) ∪ C.read.toFinset.image (fun g => g ∘ Prod.snd)

variable [Fintype W] {S : Pool X} {C : Bank W} {V : X × W → Bool} {T : Pool Y}

theorem ports_left (C : Bank W) {f : X → Bool} (hf : f ∈ S) :
    f ∘ Prod.fst ∈ ports S C := mem_union_left _ (mem_image.mpr ⟨f,hf,rfl⟩)

theorem ports_right (S : Pool X) {g : W → Bool} (hg : g ∈ C.read) :
    g ∘ Prod.snd ∈ ports S C :=
  mem_union_right _ (mem_image.mpr ⟨g,List.mem_toFinset.mpr hg,rfl⟩)

theorem read_cost (hv : Size (ports S C) V t) {x : Y → X} {w : Y → W}
    (hx : ∀ f ∈ S, f ∘ x ∈ T) (hw : Access T w C.read) :
    Size T (fun y => decide (w y ∈ accepts V (x y))) t := by
  let e (y : Y) := (x y,w y)
  have he : Projects (ports S C) T e := by
    intro f hf
    apply mem_union_left
    rcases mem_union.mp hf with h|h
    · obtain ⟨g,hg,rfl⟩ := mem_image.mp h
      exact hx g hg
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    exact hw g (List.mem_toFinset.mp hg)
  have hh : (fun y => decide (w y ∈ accepts V (x y))) = V ∘ e := by
    funext y
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    simp [accepts,e]
  rw [hh]
  exact hv.map he

theorem slot_wires (S : Pool X) (C : Bank W) (i : Fin n) :
    (fun z : X × Row W n => (z.2 i).1) ∈ ports S (C.slots n) ∧
    Access (ports S (C.slots n)) (fun z => (z.2 i).2) C.read := by
  have hh (f : Bool × W → Bool) (hf : f ∈ (Bank.one.prod C).read) :
      (fun z : X × Row W n => f (z.2 i)) ∈ ports S (C.slots n) := by
    apply ports_right (C := C.slots n) S (g := fun w : Row W n => f (w i))
    exact List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨f,hf,rfl⟩⟩
  constructor
  · exact hh Prod.fst (List.mem_append_left _ (List.mem_map.mpr ⟨id,by simp [Bank.one],rfl⟩))
  exact fun g hg => hh (g ∘ Prod.snd) (List.mem_append_right _ (List.mem_map.mpr ⟨g,hg,rfl⟩))

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
