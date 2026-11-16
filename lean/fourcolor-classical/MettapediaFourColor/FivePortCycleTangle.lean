import MettapediaFourColor.FivePortLayerWitness
import Mettapedia.GraphTheory.FourColor.PortTangleKempeRestriction

/-!
# A ten-cycle with its actual ten dangling incidences

The two halves of each cycle edge are retained. Every vertex has its two
cycle incidences and one port; a proper cycle field determines all three
colours. Splitting the ordered ports into two sets of five changes only
their names. It does not change the vertices, edges or complete field.
-/
namespace FourColor.FivePortCycleTangle

open Mettapedia.GraphTheory.FourColor
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open FivePortLayerWitness (NativeColour Proper port position)

abbrev Interior := Fin 10 × Bool
abbrev Dart := Interior ⊕ Fin 10

def locate : Dart → Fin 10 × Fin 3
  | .inl (i,false) => (i,0)
  | .inl (i,true) => (i+1,1)
  | .inr i => (i,2)

def unlocate : Fin 10 × Fin 3 → Dart
  | (i,0) => .inl (i,false)
  | (i,1) => .inl (i-1,true)
  | (i,_) => .inr i

theorem locations :
    (∀ d, unlocate (locate d) = d) ∧ (∀ x, locate (unlocate x) = x) := by
  decide +kernel

def incidence : Dart ≃ Fin 10 × Fin 3 where
  toFun := locate
  invFun := unlocate
  left_inv := locations.1
  right_inv := locations.2

def tangle : PortTangle (Fin 10) Interior (Fin 10) where
  vert := fun d => (locate d).1
  alpha := fun (i,b) => (i,!b)
  alpha_involutive := by decide +kernel
  alpha_fixfree := by decide +kernel
  no_self_loops := by decide +kernel

def localColour (field : Fin 10 → NativeColour) (x : Fin 10 × Fin 3) : NativeColour :=
  match x.2 with
  | 0 => field x.1
  | 1 => field (x.1-1)
  | _ => port field x.1

theorem interior_colour (field : Fin 10 → NativeColour) (d : Interior) :
    localColour field (locate (.inl d)) = field d.1 := by
  rcases d with ⟨i,b⟩
  cases b <;> simp [locate,localColour]

def colouring (field : Fin 10 → NativeColour) : Coloring tangle where
  color := localColour field ∘ locate
  invariant := by
    intro d
    change localColour field (locate (.inl (tangle.alpha d))) =
      localColour field (locate (.inl d))
    rw [interior_colour,interior_colour]
    rfl

theorem triple : ∀ a b : NativeColour, a ≠ 0 → b ≠ 0 → a ≠ b →
    (∀ slot : Fin 3, (match slot with | 0 => a | 1 => b | _ => b+a) ≠ 0) ∧
      Function.Injective (fun slot : Fin 3 =>
        (match slot with | 0 => a | 1 => b | _ => b+a)) := by
  decide +kernel

theorem proper (field : Fin 10 → NativeColour) (valid : Proper field) :
    IsProper (colouring field) := by
  have vertex : ∀ i, (∀ slot, localColour field (i,slot) ≠ 0) ∧
      Function.Injective (fun slot => localColour field (i,slot)) := by
    intro i
    exact triple (field i) (field (i-1)) (valid i).1 (valid (i-1)).1
      (valid i).2.symm
  constructor
  · intro d
    exact (vertex (locate d).1).1 (locate d).2
  · intro d e same different
    change (locate d).1 = (locate e).1 at same
    intro colours
    apply different
    apply incidence.injective
    apply Prod.ext same
    apply (vertex (locate d).1).2
    change localColour field ((locate d).1,(locate d).2) =
      localColour field ((locate d).1,(locate e).2)
    change localColour field ((locate d).1,(locate d).2) =
      localColour field ((locate e).1,(locate e).2) at colours
    simpa only [same] using colours

@[simp] theorem word_colour (field : Fin 10 → NativeColour) (i : Fin 10) :
    word (colouring field) i = port field i := rfl

def placement (mask : Nat) : Fin 5 ⊕ Fin 5 → Fin 10
  | .inl i => position mask true i
  | .inr i => position mask false i

theorem placement_bijective : ∀ mask : Fin 1024, FivePortLayerCode.count mask.val = 5 →
    Function.Bijective (placement mask.val) := by decide +kernel

noncomputable def orderedPorts (mask : Fin 1024) (five : FivePortLayerCode.count mask.val = 5) :
    (Fin 5 ⊕ Fin 5) ≃ Fin 10 := Equiv.ofBijective _ (placement_bijective mask five)

noncomputable def layer (mask : Fin 1024) (five : FivePortLayerCode.count mask.val = 5) :
    PortTangle (Fin 10) Interior (Fin 5 ⊕ Fin 5) :=
  PortTangleKempeRestriction.reindexed tangle (orderedPorts mask five)

noncomputable def layerColouring (mask : Fin 1024)
    (five : FivePortLayerCode.count mask.val = 5) (field : Fin 10 → NativeColour) :
    Coloring (layer mask five) where
  color := (colouring field).color ∘ Sum.map id (orderedPorts mask five)
  invariant := (colouring field).invariant

theorem layer_proper (mask : Fin 1024) (five : FivePortLayerCode.count mask.val = 5)
    (field : Fin 10 → NativeColour) (valid : Proper field) :
    IsProper (layerColouring mask five field) := by
  have good := proper field valid
  refine ⟨fun d => good.1 _,?_⟩
  intro d e same different
  apply good.2 _ _ same
  intro equality
  apply different
  exact (Equiv.sumCongr (Equiv.refl Interior) (orderedPorts mask five)).injective equality

@[simp] theorem layer_word (mask : Fin 1024) (five : FivePortLayerCode.count mask.val = 5)
    (field : Fin 10 → NativeColour) (side : Bool) (i : Fin 5) :
    word (layerColouring mask five field) (if side then Sum.inl i else Sum.inr i) =
      port field (position mask.val side i) := by
  cases side <;> rfl

end FourColor.FivePortCycleTangle
