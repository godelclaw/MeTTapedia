import Mettapedia.Computability.PNP.PNPv13JointLifted
import Mettapedia.Computability.PNP.V13FaithfulM4AdaptiveGaugeProduct
import Mettapedia.Computability.PNP.V13FaithfulM4HypothesisBoundary

/-!
# Which support annotations admit a concrete D.48 coupling?
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Support

open Finset V13Joint Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical
set_option autoImplicit false

variable {m t : ℕ}

abbrev Site (m : ℕ) := V13M4ConcreteGaugeIndex m
abbrev Prefix (m : ℕ) := V13M4ConcretePrefix m
abbrev Sample (m t : ℕ) := V13M4ConcreteWorld m t
abbrev Index (t : ℕ) := V13M4ConcreteMessageIndex t
abbrev Mask := ∀ {m : ℕ}, Prefix m → Finset (Site m)

def raw (u : Prefix m) := v13M4ConcreteObservedSupport u.gaugeObservation

def reported : Mask := fun u => u.chargedGaugeSupport

def closed : Mask := fun u => reported u ∪ raw u

def Covers (s : Mask) (m : ℕ) := ∀ u : Prefix m, raw u ⊆ s u

theorem covers_closed (m : ℕ) : Covers closed m :=
  fun _ _ h => mem_union_right _ h

theorem closed_le {s : Mask} (hc : Covers s m) (u : Prefix m) (hs : reported u ⊆ s u) :
    closed u ⊆ s u := union_subset hs (hc u)

theorem legal (u : Prefix m) (h : v13M4ConcreteLegalPrefix u) :
    closed u = reported u := by
  apply union_eq_left.mpr
  rw [reported,h.2]
  exact subset_union_left

def blank (m : ℕ) : Prefix m :=
  ⟨fun _ => none,fun _ => none,fun _ => none,∅,∅⟩

theorem blank_legal (m : ℕ) : v13M4ConcreteLegalPrefix (blank m) := by
  simp [v13M4ConcreteLegalPrefix,blank,v13M4ConcreteObservedSupport]

def model (s : Mask) : V13QuantitativeEnsemble :=
  { V13M4ConcreteE with
    gaugeSupport := fun {_ _ _} u => s u
    chargedGaugeSupportSize := fun {_ _ _} u => (s u).card }

theorem model_reported : model reported = V13M4ConcreteE := rfl

def geometry (s : Mask) : V13M4LayeredGeometry (model s) :=
  { V13M4ConcreteG with maximumDegreeBound := 2 }

def localData (s : Mask) : V13M4LocalComponents (model s) (geometry s) :=
  { V13M4ConcreteC with messageLinearConstant := 1 }

theorem still_not_rigid (s : Mask) :
    ¬ V13D8LockedMessageRigidity (model s) (geometry s) (localData s) :=
  fun h => v13M4Concrete_D8_lockedMessageRigidity_obstruction ⟨h.locked_message_rigidity⟩

end Mettapedia.Computability.PNP.V13Support
