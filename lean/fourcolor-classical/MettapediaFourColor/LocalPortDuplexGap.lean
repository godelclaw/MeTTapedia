import MettapediaFourColor.LocalPortDuplexMass

/-!
# Only the colour pair at the gap and its complement can hide a component
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Duplex
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {x y i j : W} {p q r : W → Ink}
  {a b c d e f t : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}
  {C : Set W} [Fintype W]

open Port.Dual Binary.Restore
omit [Fintype W] in
theorem disjoint_pair (m : Names a b c d) (p : W → Ink) (C : Set W) (x : W) :
    sites x (trade p a c C) b d = sites x p b d := by
  funext i
  simp only [sites,holds m.ab.symm m.bc,holds m.ad.symm m.cd.symm]

variable [G.LocallyFinite] {R : Data G}

theorem step (l : Small G R x z S) (hp : p ∈ S) (m : Readout p z a b c d) :
    let q := rotor G x z a c p
    q ∈ S ∧ q x = p x ∧ Readout q (turn z) c d b a ∧
      sign G x p a + sign G x q c = 1 := by
  have v : sites x p a c (z 0) := ⟨(l.ring.center _).ne.symm,.inl m.first⟩
  have g : rotor G x z a c p ∈ S :=
    along l.closed hp (trading (l.closed.good p hp) (present G v) m.ac)
  have f := transfer m l.ring (tight l.toLaw hp m)
  refine ⟨g,fixed_x (present G v),f,?_⟩
  have h := (parity l.turn.toLaw g f).left
  have u : sign G x (rotor G x z a c p) b = sign G x p b := saved m.ab.symm m.bc
  rw [u,(parity l.toLaw hp m).gap] at h
  exact h

theorem clear (l : Small G R x z S) (hp : p ∈ S) (m : Readout p z a b c d) :
    hidden G x p a c = 0 ∧ hidden G x p b d = 0 := by
  by_cases u : sign G x p a = 0
  · have t := none l hp m u
    exact ⟨t.2.1,t.2.2.2.2.1⟩
  obtain ⟨g,_,f,h⟩ := step l hp m
  have t := none l.turn g f (by omega)
  have k := t.2.2.1
  have j := t.2.2.2.1
  rw [symmetric] at k j
  unfold hidden rotor at k j
  rw [trade_pair] at k
  rw [disjoint_pair m.toNames] at j
  exact ⟨k,j⟩

/-- At an odd field the unique hidden component lies on the gap
direction. At an even field no such component exists. -/
theorem gap (l : Small G R x z S) (hp : p ∈ S) (m : Readout p z a b c d) :
    hidden G x p a b + hidden G x p c d = sign G x p a := by
  have u := mass l hp m
  obtain ⟨j,k⟩ := clear l hp m
  obtain ⟨g,h⟩ := clear (reverse l) hp (back m)
  unfold shadow at u
  omega

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
