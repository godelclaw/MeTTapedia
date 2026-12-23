import MettapediaFourColor.LocalPortRegionAttach
import MettapediaFourColor.LocalPortSpacing

/-!
# Partitioning one wheel into several regions

Assign the hub and petals to regions. The hub region can contain
arbitrary petals. Every other region has a nonempty proper interval
of petals. A region can include any spaced boundary positions,
each supported by one of its petals. Positions in different regions
can be adjacent.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
set_option maxSynthPendingDepth 10
variable {n k : ℕ} [NeZero k] {J V : Type} {G : SimpleGraph V} {x : V}
  {P : Index n → V} {z : Fin k → V} {L : Layout n k}

structure Partition (n k : ℕ) (J : Type) where
  hub : J
  petal : Index n → J
  pin : Fin k → Option J

namespace Partition

structure Valid (a : Partition n k J) (L : Layout n k) : Prop where
  spaced : ∀ i j, a.pin i = some j → a.pin (i+1) ≠ some j
  support : ∀ i j, a.pin i = some j → ∃ t, a.petal t = j ∧ L.Joined t i
  interval : ∀ j, j ≠ a.hub →
    (∃ h, a.petal h = j ∧ ∀ i, a.petal i = j → i ≠ h → 0 < i.val ∧ a.petal (i-1) = j) ∧
    ∃ r, a.petal r ≠ j
  active : ∃ i j, a.pin i = some j

structure Frame (G : SimpleGraph V) (x : V) (P : Index n → V)
    (z : Fin k → V) (L : Layout n k) : Prop where
  petals : Function.Injective P
  slots : Function.Injective z
  spoke : ∀ i, G.Adj x (P i)
  next : ∀ i, G.Adj (P i) (P (i+1))
  outer : ∀ i, z i ∉ core G x
  supports : ∀ t i, L.Joined t i → G.Adj (P t) (z i)
  consecutive : ∀ i j, G.Adj (z i) (z j) → i = j+1 ∨ j = i+1

def patch (a : Partition n k J) (x : V) (P : Index n → V) (z : Fin k → V) (j : J) : Set V :=
  {u | (u = x ∧ a.hub = j) ∨ (∃ i, u = P i ∧ a.petal i = j) ∨
    (∃ i, u = z i ∧ a.pin i = some j)}

def Entry (a : Partition n k J) (w : Word k) :=
  ∀ i l j, a.pin i = some j → a.pin l = some j → w i = w l

def Solves (a : Partition n k J) (L : Layout n k) :=
  ∀ w, Proper w → a.Entry w → Reaches L.Ready w

variable {a : Partition n k J} (v : Valid a L) (g : Frame G x P z L)
local notation "K" => a.patch x P z

include g
theorem center (j : J) : x ∈ K j ↔ a.hub = j := by
  refine ⟨?_,fun h => .inl ⟨rfl,h⟩⟩
  rintro (h|⟨i,e,_⟩|⟨i,e,_⟩)
  · exact h.2
  · exact ((g.spoke i).ne e).elim
  exact (g.outer i (.inl e.symm)).elim

theorem on_rim (i : Index n) (j : J) : P i ∈ K j ↔ a.petal i = j := by
  refine ⟨?_,fun h => .inr (.inl ⟨i,rfl,h⟩)⟩
  rintro (⟨e,_⟩|⟨l,e,h⟩|⟨l,e,_⟩)
  · exact ((g.spoke i).ne e.symm).elim
  · exact (g.petals e).symm ▸ h
  exact (g.outer l (.inr (e ▸ g.spoke i))).elim

theorem at_pin (i : Fin k) (j : J) : z i ∈ K j ↔ a.pin i = some j := by
  refine ⟨?_,fun h => .inr (.inr ⟨i,rfl,h⟩)⟩
  rintro (⟨e,_⟩|⟨l,e,_⟩|⟨l,e,h⟩)
  · exact (g.outer i (.inl e)).elim
  · exact (g.outer i (.inr (e.symm ▸ g.spoke l))).elim
  exact (g.slots e).symm ▸ h

theorem unique {i j : J} {u : V} (h : u ∈ K i) (e : u ∈ K j) : i = j := by
  rcases h with ⟨rfl,s⟩|⟨t,rfl,s⟩|⟨t,rfl,s⟩
  · exact s.symm.trans ((center g j).mp e)
  · exact s.symm.trans ((on_rim g t j).mp e)
  exact Option.some.inj (s.symm.trans ((at_pin g t j).mp e))

theorem outside {j : J} {u : V} (h : u ∈ K j) (off : u ∉ core G x) :
    ∃ i, u = z i ∧ a.pin i = some j := by
  rcases h with ⟨rfl,_⟩|⟨t,rfl,_⟩|m
  · exact (off (.inl rfl)).elim
  · exact (off (.inr (g.spoke t))).elim
  exact m

include v
theorem layer (j : J) : Layer G x (K j \ core G x) := by
  refine ⟨fun _ h => h.2,?_,?_⟩
  · intro u h
    obtain ⟨i,rfl,r⟩ := outside g h.1 h.2
    obtain ⟨t,_,e⟩ := v.support i j r
    exact ⟨P t,g.spoke t,g.supports t i e⟩
  intro u h w r edge
  obtain ⟨i,rfl,f⟩ := outside g h.1 h.2
  obtain ⟨l,rfl,t⟩ := outside g r.1 r.2
  rcases g.consecutive i l edge with e|e
  · exact v.spaced l j t (e ▸ f)
  exact v.spaced i j f (e ▸ t)

end Partition
end
end FourColor.Augment.Local.Port.Wheel
