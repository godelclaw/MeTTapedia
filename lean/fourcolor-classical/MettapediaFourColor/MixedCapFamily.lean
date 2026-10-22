import MettapediaFourColor.CoupledCapTemplates
import MettapediaFourColor.EvenWheelCapTemplate
import MettapediaFourColor.CappedAnnulusMap
import MettapediaFourColor.ThetaCappedBandExterior

/-!
# A mixed geometric cap family with one literal quotient interface

The cap is collapsed, an even wheel, a coupled pair, or the same coupled
disk after its specified diagonal exchange. All vertices, cyclic stars
and attachments are independent geometric constructions. Each nonterminal
cap projects to the identical pole/free-port disk in both orientations.
-/

namespace FourColor.MixedCapFamily

open SimpleGraph CappedAnnulus

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536

inductive Kind | collapsed | wheel | coupled | exchanged
  deriving DecidableEq, Fintype

def cap : Kind → CapData
  | .collapsed => CoupledCapTemplates.collapsed
  | .wheel => EvenWheelCapTemplate.certified
  | .coupled => CoupledCapTemplates.coupled
  | .exchanged => CoupledCapTemplates.exchanged

def bound : Kind → ℕ
  | .collapsed => 1
  | .wheel => 17
  | .coupled | .exchanged => 20

def cluster (k : Kind) : Set (Cap (cap k)) := {v | v.val < bound k}
instance (k : Kind) : DecidablePred (· ∈ cluster k) :=
  fun _ => inferInstanceAs (Decidable (_ < bound k))

def active : (k : Kind) → Set (Cap (cap k))
  | .collapsed => ∅
  | .wheel => {v | 1 ≤ v.val ∧ v.val < 9}
  | .coupled | .exchanged => {v | v.val < 12 ∧ v.val ≠ 2 ∧ v.val ≠ 3}

instance (k : Kind) : DecidablePred (· ∈ active k) := by
  cases k <;> unfold active <;> infer_instance

def collapse : (k : Kind) → Bool → Cap (cap k) → Cap (cap .collapsed)
  | .collapsed,_,v => v
  | .wheel,side,v => if below : v.val < 17 then 0 else
      ⟨if side then 25 - v.val else v.val - 16,by
        have h : v.val < 25 := v.isLt
        change _ < 9
        split_ifs <;> omega⟩
  | .coupled,side,v => ThetaCappedBand.collapseCap side v
  | .exchanged,side,v => ThetaCappedBand.collapseCap side v

theorem collapse_fibres : ∀ k : Kind, ∀ side : Bool, ∀ u v : Cap (cap k),
    collapse k side u = collapse k side v ↔ u = v ∨ u ∈ cluster k ∧ v ∈ cluster k := by
  intro k
  cases k <;> decide +kernel

theorem collapse_surjective : ∀ k : Kind, ∀ side : Bool,
    Function.Surjective (collapse k side) := by
  intro k
  cases k <;> decide +kernel

set_option maxHeartbeats 1000000 in
-- Check complete local edge and attachment lifts for the four finite cap shapes.
def projection (k : Kind) : CapMap (cap k) (cap .collapsed) where
  value := collapse k
  surjective := collapse_surjective k
  edge_sound := by cases k <;> decide +kernel
  attach_sound := by cases k <;> decide +kernel
  edge_complete := by cases k <;> decide +kernel
  attach_complete := by cases k <;> decide +kernel

theorem unattached : ∀ k : Kind, ∀ side : Bool, ∀ v : Cap (cap k), ∀ c : Column,
    attach (cap k) side v c → v ∉ active k := by
  intro k
  cases k <;> decide +kernel

def clusterParent : (k : Kind) → Cap (cap k) → Cap (cap k)
  | .collapsed => fun _ => 0
  | .wheel => fun v => if v.val < 9 then 0 else
      ⟨v.val - 8,by have h : v.val < 25 := v.isLt; change _ < 25; omega⟩
  | .coupled | .exchanged => ThetaCappedBand.capTreeParent true

def clusterRank : (k : Kind) → Cap (cap k) → ℕ
  | .collapsed => fun _ => 0
  | .wheel => fun v => if v = 0 then 0 else if v.val < 9 then 1 else 2
  | .coupled | .exchanged => ThetaCappedBand.capTreeRank true

def clusterRoot : (k : Kind) → Cap (cap k)
  | .collapsed | .wheel => 0
  | .coupled | .exchanged => 12

theorem cluster_parents : ∀ k : Kind, ∀ v : Cap (cap k), v ∈ cluster k →
    clusterParent k v ∈ cluster k ∧ (v ≠ clusterRoot k → (cap k).graph.Adj v (clusterParent k v) ∧
      clusterRank k (clusterParent k v) < clusterRank k v) := by
  intro k
  cases k <;> decide +kernel

theorem root_inside : ∀ k : Kind, (0 : Cap (cap k)) ∈ cluster k := by
  intro k
  cases k <;> decide +kernel

theorem cluster_root_inside : ∀ k : Kind, clusterRoot k ∈ cluster k := by
  intro k
  cases k <;> decide +kernel

theorem cluster_connected (k : Kind) : ((cap k).graph.induce (cluster k)).Connected := by
  let root : cluster k := ⟨clusterRoot k,cluster_root_inside k⟩
  let parent (v : cluster k) : cluster k := ⟨clusterParent k v.val,(cluster_parents k v.val v.property).1⟩
  apply RankedGraphConnectivity.connected _ root parent (fun v => clusterRank k v.val)
  intro v different
  exact (cluster_parents k v.val v.property).2 (fun same => different (Subtype.ext same))

def outsideColumn : (k : Kind) → Bool → Cap (cap k) → Column
  | .collapsed,_ => fun v => ⟨(2 * (v.val - 1)) % 16,Nat.mod_lt _ (by decide)⟩
  | .wheel,side => fun v => ⟨(2 * (if side then 24 - v.val else v.val - 17)) % 16,
      Nat.mod_lt _ (by decide)⟩
  | .coupled,side => fun v => if side then ThetaCappedBand.rightFreeColumn v else ThetaCappedBand.leftFreeColumn v
  | .exchanged,side => fun v => if side then ThetaCappedBand.rightFreeColumn v else ThetaCappedBand.leftFreeColumn v

theorem outside_attached : ∀ k : Kind, ∀ side : Bool, ∀ v : Cap (cap k),
    v ∉ cluster k → attach (cap k) side v (outsideColumn k side v) := by
  intro k
  cases k <;> decide +kernel

theorem internal_edge : ∀ k : Kind, k ≠ .collapsed →
    (cap k).graph.Adj 0 1 ∧ (0 : Cap (cap k)) ∈ cluster k ∧ (1 : Cap (cap k)) ∈ cluster k := by
  intro k
  cases k <;> decide +kernel

theorem source_sizes : (cap .collapsed).size = 9 ∧ (cap .wheel).size = 25 ∧
    (cap .coupled).size = 28 ∧ (cap .exchanged).size = 28 := by decide +kernel

end FourColor.MixedCapFamily
