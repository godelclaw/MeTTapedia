import MettapediaFourColor.LocalPortTallySlice

/-!
# A switch that moves the repeated colour by two positions
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}


def turn (z : Fin 5 → W) := fun i => z (i+3)

theorem Ring.turn (r : Ring G x z) : Ring G x (turn z) where
  center i := r.center _
  rim i := by
    unfold Tally.turn
    rw [add_right_comm]
    exact r.rim _
  full i h := by
    obtain ⟨j,hj⟩ := r.full i h
    exact ⟨j-3,by simp [Tally.turn,hj]⟩

theorem turn_five (z : Fin 5 → W) : turn (turn (turn (turn (turn z)))) = z := by
  funext i; fin_cases i <;> rfl

def rotor (G : SimpleGraph W) (x : W) (z : Fin 5 → W) (a c : Ink) (p : W → Ink) :=
  trade p a c (piece G (sites x p a c) (z 0))

theorem return_rotor (G : SimpleGraph W) (x : W) (z : Fin 5 → W) (a c : Ink) :
    Function.Involutive (rotor G x z a c) := by
  intro p
  unfold rotor
  rw [trade_pair,reset]

variable [Fintype W]

theorem outside (m : Readout p z a b c d) (r : Ring G x z) (n : Tight G x p a b c d) :
    z 2 ∉ piece G (sites x p a c) (z 0) := by
  intro h
  have j := (rim_pair r m).1
  have w : sites x p a c (z 0) := ⟨(r.center _).ne.symm,.inl m.first⟩
  have e := ((member w).mp h).2
  rw [n.ac2,mouths,e] at j
  simp at j

theorem transfer (m : Readout p z a b c d) (r : Ring G x z) (n : Tight G x p a b c d) :
    Readout (rotor G x z a c p) (turn z) c d b a := by
  let U := sites x p a c
  let C := piece G U (z 0)
  have f : z 0 ∈ C := self G ⟨(r.center _).ne.symm,.inl m.first⟩
  have k : z 2 ∉ C := outside m r n
  have h : z 3 ∉ C := by
    have e : piece G U (z 2) = piece G U (z 3) := same (r.rim 2)
      ⟨(r.center _).ne.symm,.inl m.second⟩ ⟨(r.center _).ne.symm,.inr m.left⟩
    have y : U (z 0) := ⟨(r.center _).ne.symm,.inl m.first⟩
    intro w
    exact k ((member y).mpr ⟨⟨(r.center _).ne.symm,.inl m.second⟩,
      e.trans ((member y).mp w).2⟩)
  refine ⟨m.toNames.cdab.abdc,?_,?_,?_,?_,?_⟩
  · exact (ite_eq_right h).trans m.left
  · exact (holds m.ad.symm m.cd.symm).mpr m.right
  · change trade p a c C (z 0) = c
    rw [trade,ite_eq_left f,m.first,Equiv.swap_apply_left]
  · exact (holds m.ab.symm m.bc).mpr m.gap
  · exact (ite_eq_right k).trans m.second

variable [G.LocallyFinite] {R : Data G}

theorem Law.turn (h : Law G R x z S) : Law G R x (turn z) S where
  toLocked := ⟨h.ring.turn,h.closed,by
    intro p hp a
    obtain ⟨i,u⟩ := h.full p hp a
    exact ⟨i-3,by simp [Tally.turn,u]⟩⟩
  geo := h.geo
  con := h.con
  five := h.five
  euler := h.euler

end
end FourColor.Augment.Local.Port.Vertex.Tally
