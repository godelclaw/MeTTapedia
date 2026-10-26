import MettapediaFourColor.TwoChordCapField
import MettapediaFourColor.BinaryBoundaryAnnulus
import MettapediaFourColor.TwoChordCapProjection

/-!
# Two reflected boundary modes of the exchanged cap

Two three-partitions of the same ten-vertex core accommodate a binary
boundary signal with opposite exceptional positions. Reversing the eight
ports interchanges the modes. The field is complete: the rigid vertices,
core and free ports are coloured together, including both triangles.

This is selected-witness reconstruction, not repair of every colouring
of the collapsed cap.
-/

namespace FourColor.TwoChordReflectedModes

open SimpleGraph Color TwoChordCap CappedAnnulus
set_option backward.isDefEq.respectTransparency false

def exceptional (mode : Bool) (j : Free) : Bool :=
  if mode then decide (j.val = 2 ∨ j.val = 6)
  else decide (j.val = 1 ∨ j.val = 5)

def partition (mode : Bool) : Core → Fin 3 :=
  if mode then ![2,0,1,2,1,0,2,0,1,2]
  else ![2,1,0,1,2,1,0,1,0,2]

def palette : Fin 3 → Color := ![c2,c1,c3]
def freeClass (mode : Bool) (j : Free) : Fin 3 := if exceptional mode j then 2 else 0
def signal (mode : Bool) (j : Free) : Color := palette (freeClass mode j)

theorem partition_proper : ∀ mode : Bool, ∀ i j : Core,
    coreGraph.Adj i j → partition mode i ≠ partition mode j := by decide +kernel
theorem free_avoids_parent : ∀ mode : Bool, ∀ j : Free,
    freeClass mode j ≠ partition mode (freeParent j) := by decide +kernel
theorem palette_injective : Function.Injective palette := by decide +kernel
theorem palette_nonzero : ∀ i : Fin 3, palette i ≠ c0 := by decide +kernel
theorem signal_binary : ∀ mode : Bool, ∀ j : Free,
    BinaryBoundaryAnnulus.Binary (signal mode j) := by decide +kernel
theorem reflected_signal : ∀ mode : Bool, ∀ j : Free,
    signal (!mode) (mirror j) = signal mode j := by decide +kernel

def indexValue (mode : Bool) : Index → Color
  | .inl i => palette (partition mode i)
  | .inr (.inl _) => c0
  | .inr (.inr j) => signal mode j

theorem index_valid (mode : Bool) : ∀ p q : Index,
    indexedAdj p q → indexValue mode p ≠ indexValue mode q := by
  rintro (i | (r | j)) (k | (s | l)) edge
  all_goals simp only [indexedAdj] at edge
  all_goals simp only [indexValue]
  · exact fun same => partition_proper mode i k edge (palette_injective same)
  · exact palette_nonzero _
  · rw [edge]
    exact fun same => free_avoids_parent mode l (palette_injective same.symm)
  · exact (palette_nonzero _).symm
  · exact (palette_nonzero _).symm
  · rw [edge]
    exact fun same => free_avoids_parent mode j (palette_injective same)
  · exact palette_nonzero _

noncomputable section

def capField (mode : Bool) : TwoChordCap.graph.Coloring Color :=
  .mk (fun v => indexValue mode (indexEquiv.symm v)) (by
    intro u v edge
    apply index_valid
    apply edges_classified
    simpa only [show ofIndex = indexEquiv from rfl,indexEquiv.apply_symm_apply] using edge)

theorem field_at (mode : Bool) (p : Index) :
    capField mode (ofIndex p) = indexValue mode p := by
  change indexValue mode (indexEquiv.symm (indexEquiv p)) = indexValue mode p
  rw [indexEquiv.symm_apply_apply]

theorem boundary_profile (mode : Bool) (v : Cap) (c : Column)
    (attached : certified.attach false v c) :
    capField mode v = c0 ∨
      capField mode v = signal mode (BinaryBoundaryAnnulus.freeIndex c) := by
  rw [← indexEquiv.apply_symm_apply v] at attached ⊢
  generalize indexEquiv.symm v = p at *
  change certified.attach false (ofIndex p) c at attached
  change capField mode (ofIndex p) = c0 ∨
    capField mode (ofIndex p) = signal mode (BinaryBoundaryAnnulus.freeIndex c)
  simp only [field_at]
  rcases p with i | (r | j)
  · exact (core_unattached i c attached).elim
  · exact Or.inl rfl
  · exact Or.inr (congrArg (signal mode) (free_attached_index j c attached))

/-- A mode supplies an actual whole cap and all annular rows at every length. -/
def annularField (mode : Bool) (n : ℕ) :
    (CappedAnnulus.graph certified CoupledCapTemplates.collapsed n).Coloring Color :=
  BinaryBoundaryAnnulus.colouring (signal mode) (signal_binary mode)
    certified (capField mode) (boundary_profile mode) n

def renamed (mode : Bool) (p : Color ≃ Color) : TwoChordCap.graph.Coloring Color :=
  .mk (fun v => p (capField mode v)) (fun edge same =>
    (capField mode).valid edge (p.injective same))

theorem renamed_profile (mode : Bool) (p : Color ≃ Color) (v : Cap) (c : Column)
    (attached : certified.attach false v c) :
    renamed mode p v = p c0 ∨
      renamed mode p v = p (signal mode (BinaryBoundaryAnnulus.freeIndex c)) := by
  rcases boundary_profile mode v c attached with same | same
  · exact Or.inl (congrArg p same)
  · exact Or.inr (congrArg p same)

def active : Set Cap := {v | v.val < 12 ∧ v.val ≠ 2 ∧ v.val ≠ 3}
instance : DecidablePred (· ∈ active) := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
theorem core_active : ∀ i : Core, coreVertex i ∈ active := by decide +kernel
theorem rigid_collapsed : ∀ r : Rigid, collapse false (rigidVertex r) = 0 := by decide +kernel

theorem cap_fixed (mode : Bool) (v : Cap) (outside : v ∉ active) :
    capField mode v = BinaryBoundaryAnnulus.leftValue (signal mode) (collapse false v) := by
  rw [← indexEquiv.apply_symm_apply v] at outside ⊢
  generalize indexEquiv.symm v = p at *
  change capField mode (ofIndex p) = _
  rw [field_at]
  rcases p with i | (r | j)
  · exact (outside (core_active i)).elim
  · change c0 = BinaryBoundaryAnnulus.leftValue (signal mode) (collapse false (rigidVertex r))
    rw [rigid_collapsed]
    rfl
  · change signal mode j =
      BinaryBoundaryAnnulus.leftValue (signal mode) (collapse false (freeVertex j))
    fin_cases j <;> rfl

theorem renamed_fixed (mode : Bool) (p : Color ≃ Color) (v : Cap) (outside : v ∉ active) :
    renamed mode p v = p (BinaryBoundaryAnnulus.leftValue (signal mode) (collapse false v)) :=
  congrArg p (cap_fixed mode v outside)

end
end FourColor.TwoChordReflectedModes
