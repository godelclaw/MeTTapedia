import MettapediaFourColor.FanCapProjection
import MettapediaFourColor.KempeConservedBlock
import MettapediaFourColor.FacialContractTransportNative

/-!
# Native consumers of the retained fan cap

The two previously supplied spherical triangulations have different caps
and different leading-five paths. Every complete single-edge contraction
assignment enters the cap interpretation. Explicit zero-gap sources cannot
colour the fan with its boundary fixed, so cap reconstruction is not being
mistaken for a full fan repair.
-/

namespace FourColor.FanCapProjectionNative

open Color SimpleGraph FanCapProjection BoundaryTriangleContractRepair

set_option maxRecDepth 32768

namespace Degree7

def seed : Seed FacialContractTransportNative.Degree7.graph
    (FacialContractTransport.marked 9 11) where
  atVertex := ![0,1,2,6,7,8,9,12,13]
  far := 5
  edges := by decide +kernel

def middle : List (Fin 16) := [3,4]

theorem exact_boundary : fullBoundary seed middle = [0,1,2,3,4,5,6,7,8] := rfl

def values : Fin 16 → Color :=
  ![c0,c2,c0,c1,c2,c0,c1,c0,c1,c1,c3,c1,c2,c3,c3,c3]

def source : Assignment FacialContractTransportNative.Degree7.graph
    (FacialContractTransport.marked 9 11) := ⟨values,by decide +kernel⟩

theorem zero_gap : (middleTrace seed middle source.val).sum = 0 := by decide +kernel

/-- Every native source supplies the same cap when its middle gap vanishes. -/
theorem cap (k : Assignment FacialContractTransportNative.Degree7.graph
    (FacialContractTransport.marked 9 11))
    (zero : (middleTrace seed middle k.val).sum = 0) :
    KempeBoundarySplit.GraphTrace FanCapProjection.graph ring
      (capWord (trace ((fullBoundary seed middle).map k.val))) := by
  rw [cap_word seed middle k.val ((zero_gap_iff seed middle k.val).mp zero)]
  exact source_cap seed middle k zero

theorem source_cap_proper : KempeBoundarySplit.GraphTrace FanCapProjection.graph ring
    (capWord (trace ((fullBoundary seed middle).map source.val))) := cap source zero_gap

/-- The projected cap does not imply reconstruction with the source boundary fixed. -/
theorem no_fixed_boundary : ¬ ∃ f : Fin 5 → Color,
    ∀ i j : Fin 14, FacialContractTransportNative.Degree7.graph.Adj i.castSucc.castSucc
      j.castSucc.castSucc →
        (if h : i.val < 9 then values ⟨i.val,by omega⟩ else f ⟨i.val-9,by omega⟩) ≠
        (if h : j.val < 9 then values ⟨j.val,by omega⟩ else f ⟨j.val-9,by omega⟩) := by
  decide +kernel

end Degree7

namespace Degree8

def seed : Seed FacialContractTransportNative.Degree8.graph
    (FacialContractTransport.marked 10 13) where
  atVertex := ![0,1,2,7,8,9,10,14,15]
  far := 6
  edges := by decide +kernel

def middle : List (Fin 18) := [3,4,5]

theorem exact_boundary : fullBoundary seed middle = [0,1,2,3,4,5,6,7,8,9] := rfl

def values : Fin 18 → Color :=
  ![c0,c2,c0,c1,c0,c2,c0,c1,c0,c2,c1,c2,c3,c1,c2,c3,c3,c3]

def source : Assignment FacialContractTransportNative.Degree8.graph
    (FacialContractTransport.marked 10 13) := ⟨values,by decide +kernel⟩

theorem zero_gap : (middleTrace seed middle source.val).sum = 0 := by decide +kernel

theorem cap (k : Assignment FacialContractTransportNative.Degree8.graph
    (FacialContractTransport.marked 10 13))
    (zero : (middleTrace seed middle k.val).sum = 0) :
    KempeBoundarySplit.GraphTrace FanCapProjection.graph ring
      (capWord (trace ((fullBoundary seed middle).map k.val))) := by
  rw [cap_word seed middle k.val ((zero_gap_iff seed middle k.val).mp zero)]
  exact source_cap seed middle k zero

theorem source_cap_proper : KempeBoundarySplit.GraphTrace FanCapProjection.graph ring
    (capWord (trace ((fullBoundary seed middle).map source.val))) := cap source zero_gap

theorem no_fixed_boundary : ¬ ∃ f : Fin 6 → Color,
    ∀ i j : Fin 16, FacialContractTransportNative.Degree8.graph.Adj
      (Fin.castLE (by decide) i) (Fin.castLE (by decide) j) →
        (if h : i.val < 10 then values ⟨i.val,by omega⟩ else f ⟨i.val-10,by omega⟩) ≠
        (if h : j.val < 10 then values ⟨j.val,by omega⟩ else f ⟨j.val-10,by omega⟩) := by
  decide +kernel

end Degree8

namespace ConservationControl

def field : Fin 4 → Color := ![c2,c2,c3,c3]
def block : Finset (Fin 4) := {0,1}
def gram : Chromogram := [.push,.push,.pop1,.pop1]
def mate : Fin 4 → Fin 4 := ![3,2,1,0]

theorem initial : matchg [] (List.ofFn field) gram := by decide +kernel
theorem zero_sum : KempeConservedBlock.total block field = 0 := by decide +kernel
theorem switched : matchg [] (List.ofFn (KempeIntervalRepair.switch field 0 3)) gram := by
  decide +kernel
theorem changed_sum :
    KempeConservedBlock.total block (KempeIntervalRepair.switch field 0 3) = c1 := by
  decide +kernel

/-- A zero sum at one word does not supply the conserved-block hypothesis. -/
theorem not_conserved : ¬ ∀ d : Fin 4 → Color, matchg [] (List.ofFn d) gram →
    KempeConservedBlock.total block d = 0 := by
  intro all
  have h := all _ switched
  rw [changed_sum] at h
  cases h

end ConservationControl

end FourColor.FanCapProjectionNative
