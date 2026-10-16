import Mettapedia.GraphTheory.FourColor.L0SourceParityReturnObstruction
import Mettapedia.GraphTheory.Kempe.AnchoredChains
import Mettapedia.GraphTheory.Kempe.Symm

/-! # Canonical boundary normalization can return to the identical field

The literal exterior is reused from the source-parity return obstruction.
Two actual blue/purple boundary components cover every active edge.
Switching them successively and then permuting those two colours restores
all original edge colours. Every blue/purple component meets a port.

A different current red/purple component at the same intermediate field
instead supplies a literal rim witness. Native rotation and the marked
face counts 13, 2, 13 are independently replayed; those face counts are
not asserted as kernel theorems here. This rejects preservation of an
intermediate geometric gain by this normalization, not unrestricted L0.
-/

namespace Mettapedia.GraphTheory.FourColor.L0BoundaryRoundTripObstruction

open _root_.SimpleGraph FullereneL0ColourContract
open GoertzelV24PortTangleGluing.PortTangle
open L0SourceParityReturnObstruction (Edge Field exterior port taitWord inc neighbours)

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

private theorem neighbours_iff : ∀ e f, exterior.Adj e f ↔ f ∈ neighbours e := by
  decide +kernel

def value0 : Edge → Fin 3 := ![2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 0, 0, 2, 1, 1, 0, 2, 1, 2, 2, 1, 0, 0, 1, 2, 0, 1, 1, 0, 0, 2, 2, 0, 1, 2, 0, 2, 2, 0, 1, 2, 1, 2, 1, 0, 2, 0, 1, 2, 0, 1, 2, 2, 0, 0, 1, 1, 2, 0, 2, 1, 1, 0, 2, 1, 2, 0, 1, 0, 2, 2, 0, 1, 1, 1, 2, 2, 1, 0, 0]
def value1 : Edge → Fin 3 := ![1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 0, 0, 1, 2, 2, 0, 1, 2, 1, 1, 2, 0, 0, 2, 2, 0, 1, 1, 0, 0, 2, 1, 0, 2, 1, 0, 1, 1, 0, 1, 2, 1, 2, 2, 0, 1, 0, 2, 1, 0, 2, 1, 2, 0, 0, 1, 1, 2, 0, 1, 2, 2, 0, 1, 2, 1, 0, 2, 0, 1, 1, 0, 2, 2, 1, 2, 1, 2, 0, 0]
def value2 : Edge → Fin 3 := ![1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 0, 0, 1, 2, 2, 0, 1, 2, 1, 1, 2, 0, 0, 2, 1, 0, 2, 2, 0, 0, 1, 1, 0, 2, 1, 0, 1, 1, 0, 2, 1, 2, 1, 2, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0, 0, 2, 2, 1, 0, 1, 2, 2, 0, 1, 2, 1, 0, 2, 0, 1, 1, 0, 2, 2, 2, 1, 1, 2, 0, 0]
def value3 : Edge → Fin 3 := ![1, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 0, 0, 1, 2, 2, 0, 1, 2, 1, 1, 2, 0, 0, 2, 2, 0, 1, 1, 0, 0, 2, 1, 0, 2, 1, 0, 1, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 2, 1, 0, 2, 1, 2, 0, 0, 1, 1, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 1, 1, 0, 2, 0, 1, 2, 1, 0, 2, 0]

def values : Fin 4 → Edge → Fin 3 := ![value0,value1,value2,value3]
private theorem values_valid : ∀ i e, ∀ f ∈ neighbours e, values i e ≠ values i f := by
  decide +kernel

def field (i : Fin 4) : Field := .mk (values i) (by
  intro e f adj
  exact values_valid i e f ((neighbours_iff e f).mp adj))

def chains : Fin 3 → List Edge := ![[80, 76, 55, 54, 52, 51, 49, 47, 38, 4, 3, 9, 35, 37, 41, 13, 11, 6, 7, 24, 23, 21, 22, 77, 73, 71, 69, 2, 0, 18, 20, 27, 16, 17, 40, 68, 67, 65, 63, 64, 74, 81],
  [78, 61, 60, 46, 45, 44, 43, 34, 31, 28, 30, 56, 59, 79],
  [81, 72, 71, 66, 65, 50, 47, 48, 68, 1, 2, 70, 77, 82]]
def pairs : Fin 3 → Fin 3 × Fin 3 := ![(1,2),(1,2),(0,2)]
def before : Fin 3 → Fin 4 := ![0,1,1]
def after : Fin 3 → Fin 4 := ![1,2,3]

private theorem chains_good : ∀ i : Fin 3,
    (chains i).IsChain exterior.Adj ∧
    (∀ e ∈ chains i, field (before i) e = (pairs i).1 ∨ field (before i) e = (pairs i).2) ∧
    (∀ e ∈ chains i, ∀ f, exterior.Adj e f →
      field (before i) f = (pairs i).1 ∨ field (before i) f = (pairs i).2 → f ∈ chains i) ∧
    (chains i).head! ∈ chains i := by
  have checked : ∀ i : Fin 3,
      (chains i).IsChain (fun e f => f ∈ neighbours e) ∧
      (∀ e ∈ chains i, field (before i) e = (pairs i).1 ∨ field (before i) e = (pairs i).2) ∧
      (∀ e ∈ chains i, ∀ f ∈ neighbours e,
        field (before i) f = (pairs i).1 ∨ field (before i) f = (pairs i).2 → f ∈ chains i) ∧
      (chains i).head! ∈ chains i := by decide +kernel
  intro i
  obtain ⟨path,active,closed,based⟩ := checked i
  refine ⟨path.imp (fun e f h => (neighbours_iff e f).mpr h),active,?_,based⟩
  intro e he f adj hf
  exact closed e he f ((neighbours_iff e f).mp adj) hf

private theorem root_active : ∀ i : Fin 3,
    field (before i) (chains i).head! = (pairs i).1 ∨
      field (before i) (chains i).head! = (pairs i).2 := by decide +kernel

def component (i : Fin 3) :
    ((field (before i)).bicoloredSubgraph (pairs i).1 (pairs i).2).ConnectedComponent :=
  ((field (before i)).bicoloredSubgraph (pairs i).1 (pairs i).2).connectedComponentMk
    ⟨(chains i).head!,root_active i⟩

theorem actual_switch (i : Fin 3) :
    field (after i) = (field (before i)).swapOnKempeComponent
      (pairs i).1 (pairs i).2 (component i) := by
  apply DFunLike.ext
  intro e
  rw [(field (before i)).swap_apply_of_chain _ _ (component i) (chains i)
    (chains_good i).1 (chains_good i).2.1 (chains_good i).2.2.1
    (chains_good i).2.2.2 ((field (before i)).mem_kempeComponentSet_self (root_active i)) e]
  revert i e
  decide +kernel

theorem physical_step (i : Fin 3) : exterior.KempeStep (field (before i)) (field (after i)) :=
  ⟨(pairs i).1,(pairs i).2,component i,actual_switch i⟩

def normalized : Field := .mk (fun e => Equiv.swap 1 2 (field 2 e)) (by
  intro e f adj same
  exact (field 2).valid adj ((Equiv.swap 1 2).injective same))

/-- Equality of complete colourings, not just equality of their port words. -/
theorem normalized_eq_original : normalized = field 0 := by
  apply DFunLike.ext
  intro e
  change Equiv.swap 1 2 (values 2 e) = values 0 e
  revert e
  decide +kernel

/-- The global palette permutation is also physically reachable, using
the inverse of the two actual component switches. -/
theorem palette_history : normalized ∈ exterior.KempeClosure (field 2) := by
  rw [normalized_eq_original]
  exact (Relation.ReflTransGen.single (physical_step 1).symm).tail (physical_step 0).symm

theorem boundary_footprints : ∀ p : Fin 6,
    (port p ∈ chains 0 ↔ p = 2 ∨ p = 3) ∧
      (port p ∈ chains 1 ↔ p = 0 ∨ p = 1) ∧
      (port p ∈ chains 2 ↔ p = 3 ∨ p = 4) := by decide +kernel

/-- Every current blue/purple component has an actual boundary anchor. -/
theorem no_closed_blue_purple
    (K : ((field 0).bicoloredSubgraph 1 2).ConnectedComponent) :
    ∃ p : Fin 6, port p ∈ (field 0).kempeComponentSet 1 2 K := by
  have cover : ∀ e, field 0 e = 1 ∨ field 0 e = 2 → e ∈ chains 0 ∨ e ∈ chains 1 := by
    decide +kernel
  have good : ∀ i : Fin 2, (chains i.castSucc).IsChain exterior.Adj ∧
      (∀ e ∈ chains i.castSucc, field 0 e = 1 ∨ field 0 e = 2) := by
    have checked : ∀ i : Fin 2, (chains i.castSucc).IsChain (fun e f => f ∈ neighbours e) ∧
        (∀ e ∈ chains i.castSucc, field 0 e = 1 ∨ field 0 e = 2) := by decide +kernel
    intro i
    exact ⟨(checked i).1.imp (fun e f h => (neighbours_iff e f).mpr h),(checked i).2⟩
  obtain ⟨v,hv,rfl⟩ := (field 0).exists_eq_mk_of_kempeComponent K
  rcases cover v hv with first | second
  · exact ⟨2,(field 0).mem_component_along_chain 1 2 _ (chains 0)
      (good 0).1 (good 0).2 first (by decide +kernel)
      ((field 0).mem_kempeComponentSet_self hv)⟩
  · exact ⟨0,(field 0).mem_component_along_chain 1 2 _ (chains 1)
      (good 1).1 (good 1).2 second (by decide +kernel)
      ((field 0).mem_kempeComponentSet_self hv)⟩

def rim : Fin 9 → Color := ![red, blue, red, purple, blue, red, blue, purple, purple]

theorem original_path : OldExtension (taitWord (field 0)) ![purple,blue,red] := by
  decide +kernel

theorem first_two_words :
    taitWord (field 0) = ![blue,purple,purple,blue,red,red] ∧
      taitWord (field 1) = ![blue,purple,blue,purple,red,red] := by decide +kernel

theorem literal_rim : NewExtension (taitWord (field 3)) rim := by decide +kernel

theorem rim_colouring : Nonempty (Col expanded (taitWord (field 3))) :=
  ⟨⟨newField _ rim,(new_proper_iff _ _).mpr literal_rim,rfl⟩⟩

theorem repair_history : field 3 ∈ exterior.KempeClosure (field 0) :=
  (Relation.ReflTransGen.single (physical_step 0)).tail (physical_step 2)

/-- Both continuations use literally the same complete intermediate field. -/
theorem shared_intermediate_fork :
    exterior.KempeStep (field 0) (field 1) ∧
      exterior.KempeStep (field 1) (field 2) ∧ normalized = field 0 ∧
      exterior.KempeStep (field 1) (field 3) ∧
      Nonempty (Col expanded (taitWord (field 3))) :=
  ⟨physical_step 0,physical_step 1,normalized_eq_original,physical_step 2,rim_colouring⟩

end
end Mettapedia.GraphTheory.FourColor.L0BoundaryRoundTripObstruction
