import Mettapedia.GraphTheory.FourColor.L0JunctionPlacement

/-! # Noncrossing after attaching the retained L₀ path

The original exterior is observed by its actual two-colour boundary mate.
The retained three-vertex path supplies three cubic stars. Compressing
exterior paths retains their joint connections; no bound on their lengths
or independent choices of their endpoints is imposed.
-/

namespace Mettapedia.GraphTheory.FourColor.L0AuxiliaryNoncrossing

open Color FullereneL0ColourContract L0PentagonTrapExtraction L0JunctionPlacement
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PhysicalKempeNoncrossingClosure PortTangleKempeHistory PortTangleKempeRestriction
open scoped Matrix

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

/-- Six exterior ports, two new exposed ends, and two internal path edges. -/
abbrev Node := Fin 10

def exteriorNode (p : Fin 6) : Node := p.castAdd 4

def displayed : Fin 5 → Node := ![0,6,7,4,5]

def star : Fin 3 → Finset Node := ![{6,1,8},{8,2,9},{9,3,7}]

def pathActive (bits : Fin 7 → Bool) : Node → Bool :=
  ![false,bits 1,bits 3,bits 5,false,false,bits 0,bits 6,bits 2,bits 4]

def GoodBits (bits : Fin 7 → Bool) : Prop :=
  ∀ v : Fin 3, ((star v).filter fun n => pathActive bits n = true).card = 2

instance (bits : Fin 7 → Bool) : Decidable (GoodBits bits) := by
  unfold GoodBits
  infer_instance

def network (mate : Fin 6 → Fin 6) (bits : Fin 7 → Bool) : SimpleGraph Node where
  Adj x y := x ≠ y ∧
    ((∃ p : Fin 6, (x = exteriorNode p ∧ y = exteriorNode (mate p)) ∨
        (y = exteriorNode p ∧ x = exteriorNode (mate p))) ∨
      pathActive bits x = true ∧ pathActive bits y = true ∧
        ∃ v : Fin 3, x ∈ star v ∧ y ∈ star v)
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm,?_⟩
    rcases h.2 with ⟨p,arc⟩ | ⟨hx,hy,v,hvx,hvy⟩
    · exact Or.inl ⟨p,arc.symm⟩
    · exact Or.inr ⟨hy,hx,v,hvy,hvx⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

instance (mate : Fin 6 → Fin 6) (bits : Fin 7 → Bool) :
    DecidableRel (network mate bits).Adj := by
  dsimp [network]
  infer_instance

def crossing : Fin 5 → (Fin 5 × Fin 5) × (Fin 5 × Fin 5) :=
  ![((0,2),(1,3)),((0,2),(1,4)),((0,3),(1,4)),((0,3),(2,4)),((1,3),(2,4))]

def NoCrossing (mate : Fin 6 → Fin 6) (bits : Fin 7 → Bool) : Prop :=
  ∀ i : Fin 5,
    ¬ ((network mate bits).Reachable (displayed (crossing i).1.1) (displayed (crossing i).1.2) ∧
      (network mate bits).Reachable (displayed (crossing i).2.1) (displayed (crossing i).2.2))

private instance (mate : Fin 6 → Fin 6) : Decidable (IsNoncrossingMatching mate) := by
  unfold IsNoncrossingMatching ChordsCross
  infer_instance

private instance (mate : Fin 6 → Fin 6) (bits : Fin 7 → Bool) :
    Decidable (NoCrossing mate bits) := by
  unfold NoCrossing
  infer_instance

/-- A small row mask is only a proposed connectivity observation. Its
edge invariance and separating values are checked independently below. -/
def initialMask (mate : Fin 6 → Fin 6) (bits : Fin 7 → Bool) (x : Node) : Nat :=
  (List.finRange 10).foldl
    (fun mask y => if x = y ∨ (network mate bits).Adj x y then mask ||| (1 <<< y.val) else mask) 0

def labelRows (mate : Fin 6 → Fin 6) (bits : Fin 7 → Bool) : Array Nat :=
  (List.finRange 10).foldl
    (fun rows k => Array.ofFn fun x : Node =>
      if (rows[x.val]!).testBit k.val then rows[x.val]! ||| rows[k.val]! else rows[x.val]!)
    (Array.ofFn (initialMask mate bits))

def LabelCertificate (mate : Fin 6 → Fin 6) (bits : Fin 7 → Bool) : Prop :=
  let rows := labelRows mate bits
  (∀ x y : Node, (network mate bits).Adj x y → rows[x.val]! = rows[y.val]!) ∧
    ∀ i : Fin 5,
      rows[(displayed (crossing i).1.1).val]! ≠ rows[(displayed (crossing i).1.2).val]! ∨
      rows[(displayed (crossing i).2.1).val]! ≠ rows[(displayed (crossing i).2.2).val]!

private instance (mate : Fin 6 → Fin 6) (bits : Fin 7 → Bool) :
    Decidable (LabelCertificate mate bits) := by
  unfold LabelCertificate
  infer_instance

private theorem finite_labels : ∀ mate : Equiv.Perm (Fin 6),
    (∀ p, mate (mate p) = p) → IsNoncrossingMatching mate →
      ∀ bits : Fin 7 → Bool, GoodBits bits → LabelCertificate mate bits := by
  decide +kernel

private theorem label_eq_of_reachable (mate : Fin 6 → Fin 6) (bits : Fin 7 → Bool)
    (certificate : LabelCertificate mate bits) {x y : Node}
    (path : (network mate bits).Reachable x y) :
    (labelRows mate bits)[x.val]! = (labelRows mate bits)[y.val]! := by
  obtain ⟨walk⟩ := path
  induction walk with
  | nil => rfl
  | cons edge _ ih => exact (certificate.1 _ _ edge).trans ih

/-- The small labelling check entails genuine disconnection of every
crossing pair of boundary chords in the finite observation graph. -/
theorem network_noncrossing (mate : Fin 6 → Fin 6) (involutive : Function.Involutive mate)
    (noncrossing : IsNoncrossingMatching mate) (bits : Fin 7 → Bool) (good : GoodBits bits) :
    NoCrossing mate bits := by
  let permutation : Equiv.Perm (Fin 6) := ⟨mate,mate,involutive,involutive⟩
  have certificate := finite_labels permutation involutive noncrossing bits good
  intro i ⟨first,second⟩
  rcases certificate.2 i with h | h
  · exact h (label_eq_of_reachable mate bits certificate first)
  · exact h (label_eq_of_reachable mate bits certificate second)

end Mettapedia.GraphTheory.FourColor.L0AuxiliaryNoncrossing
