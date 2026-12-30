import MettapediaFourColor.LocalPortDuplexMate

/-!
# The sign measures the entire hidden population in a smallest slice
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
variable [G.LocallyFinite] {R : Data G}

theorem mass (l : Small G R x z S) (hp : p ∈ S) (m : Readout p z a b c d) :
    shadow G x p a b c d = sign G x p a := by
  obtain ⟨q,h,v⟩ := mate l hp m
  obtain ⟨i,u⟩ : ∃ i, q i ≠ p i := by
    by_contra! e
    exact h (funext e)
  rw [← (parity l.toLaw hp m).read]
  apply Eq.symm
  apply Nat.mod_eq_of_lt
  have ab := possible u (v a b m.ab)
  have ac := possible u (v a c m.ac)
  have ad := possible u (v a d m.ad)
  have bc := possible u (v b c m.bc)
  have bd := possible u (v b d m.bd)
  have cd := possible u (v c d m.cd)
  obtain ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_⟩ := m
  unfold shadow
  clear h v l hp
  grind

theorem none (l : Small G R x z S) (hp : p ∈ S) (m : Readout p z a b c d)
    (u : sign G x p a = 0) :
    hidden G x p a b = 0 ∧ hidden G x p a c = 0 ∧ hidden G x p a d = 0 ∧
    hidden G x p b c = 0 ∧ hidden G x p b d = 0 ∧ hidden G x p c d = 0 := by
  have h := mass l hp m
  unfold shadow at h
  omega

theorem Small.turn (h : Small G R x z S) : Small G R x (Tally.turn z) S :=
  ⟨h.toLaw.turn,h.size⟩

theorem reverse (h : Small G R x z S) : Small G R x (fun i => z (2-i)) S where
  ring := by
    refine ⟨fun _ => h.ring.center _,fun i => ?_,fun i hi => ?_⟩
    · convert (h.ring.rim (2-(i+1))).symm using 1
      rw [show (2 : Fin 5)-(i+1)+1 = 2-i by abel]
    obtain ⟨j,u⟩ := h.ring.full i hi
    exact ⟨2-j,by simpa using u⟩
  closed := h.closed
  full p hp a := by
    obtain ⟨j,u⟩ := h.full p hp a
    exact ⟨2-j,by simpa using u⟩
  geo := h.geo
  con := h.con
  five := h.five
  euler := h.euler
  size := h.size

omit [G.LocallyFinite] [Fintype W] in
theorem back (h : Readout p z a b c d) : Readout p (fun i => z (2-i)) a b d c :=
  ⟨h.toNames.abdc,h.second,h.gap,h.first,h.right,h.left⟩

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
