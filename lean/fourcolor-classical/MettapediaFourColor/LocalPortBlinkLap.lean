import MettapediaFourColor.LocalPortBlinkBeats

/-!
# Reversibility and implementation of a full circuit
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Blink
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x y u v : W} {p q : W → Ink}
  {a b c d t : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)} {i : Fin 5}
variable {n : ℕ} {r : W → Ink}

/-- The labels are put back in the same frame at the end of the circuit.
One circuit is five actual turns, followed by a relabelling and a reset
of the isolated centre. Neither of the last two operations is counted as a turn. -/
def Lap (G : SimpleGraph W) (x : W) (z : Fin 5 → W) (p q : W → Ink) :=
  ∃ (j : Fin 5) (a b c d : Ink) (s : Equiv.Perm Ink),
    Waiting G x (start z j) a b c d p 5 ∧
    s c = a ∧ s d = b ∧ s b = c ∧ s a = d ∧
    change x s (p x) (fly G x (start z j) a b c d p) = q

theorem proceed (l : Disk G x z) (ok : Vertex.Proper (holeAt G x) p)
    (no : ¬ Finish G x 5 p) : ∃ q, Lap G x z p q := by
  obtain ⟨j,a,b,c,d,w⟩ := entry l ok no
  have v := w.read.toNames
  obtain ⟨s,e,f,g,h⟩ := permute v.cdab.abdc v
  exact ⟨_,j,a,b,c,d,s,w,e,f,g,h,rfl⟩

theorem Lap.returns (e : Lap G x z p q) : Return G x z p q := by
  obtain ⟨_,_,_,_,_,s,w,h,k,l,m,rfl⟩ := e
  exact (w.returned s h k l m).back

theorem Lap.steps (e : Lap G x z p q) :
    ∃ (s : Equiv.Perm Ink) (r : W → Ink), BeatsAt G x 5 p r ∧ change x s (p x) r = q := by
  obtain ⟨j,a,b,c,d,s,w,_,_,_,_,rfl⟩ := e
  exact ⟨s,_,w.solid,rfl⟩

theorem read_unique {j : Fin 5} {a' b' c' d' : Ink}
    (m : Readout p (start z i) a b c d) (k : Readout q (start z j) a' b' c' d')
    (h : ∀ l, p (z l) = q (z l)) :
    i = j ∧ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have s (l) : p (start z j l) = q (start z j l) := h _
  have g : i = j := agree m (by
    have r := (s 0).trans (k.first.trans (k.second.symm.trans (s 2).symm))
    simpa [start] using r)
  subst i
  exact ⟨rfl,m.first.symm.trans ((s _).trans k.first),
    m.gap.symm.trans ((s _).trans k.gap),m.left.symm.trans ((s _).trans k.left),
    m.right.symm.trans ((s _).trans k.right)⟩

/-- Two different inputs cannot lead to the same output. The restored rim
recovers the starting orientation and all four names. -/
theorem Lap.backwards (e : Lap G x z p r) (f : Lap G x z q r) : p = q := by
  have a1 := e.returns
  have a2 := f.returns
  have C := a1.center.symm.trans a2.center
  obtain ⟨i,a,b,c,d,s,w,e1,e2,e3,e4,t⟩ := e
  obtain ⟨j,u,v,k,l,o,y,f1,f2,f3,f4,g⟩ := f
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := read_unique w.read y.read
    (fun h => (a1.border h).symm.trans (a2.border h))
  have eq : s = o := by
    apply Equiv.ext
    intro h
    rcases w.read.toNames.cover h with rfl|rfl|rfl|rfl
    exacts [e4.trans f4.symm,e3.trans f3.symm,e1.trans f1.symm,e2.trans f2.symm]
  subst o
  rw [← C] at g
  exact fly_inj G x _ _ _ _ _ (change_inj _ _ _
    ((same_center ..).trans (C.trans (same_center ..).symm)) (t.trans g.symm))

/-! ## Lifting both phases to actual component paths in the common exterior -/

theorem Finish.place (h : Finish G x n p) (ok : Vertex.Proper (holeAt G x) p) :
    ∃ q, Vertex.Route (holeAt G x) p q ∧ Vertex.Proper G q := by
  induction h with
  | @ready n p c k =>
    exact ⟨_,Moment.isolated (G := G) (I := (· = x)) (u := x) rfl p c,
      (Binary.Restore.place ok c).mpr k⟩
  | more e _ ih =>
    obtain ⟨q,r,g⟩ := ih (Vertex.route_proper ok (.single e))
    exact ⟨q,.head e r,g⟩

theorem Lap.input (e : Lap G x z p q) : Vertex.Proper (holeAt G x) p := by
  obtain ⟨_,_,_,_,_,_,w,_⟩ := e
  exact w.ok

theorem Lap.output (e : Lap G x z p q) : Vertex.Proper (holeAt G x) q := by
  have ok := e.input
  obtain ⟨s,r,f,rfl⟩ := e.steps
  rintro i j ⟨ii,jj,h⟩
  rw [change,Function.update_of_ne ii,Function.update_of_ne jj]
  exact s.injective.ne (Vertex.route_proper ok f.route ⟨ii,jj,h⟩)

theorem Lap.changes (e : Lap G x z p q) (l : Disk G x z)
    (xy : x ≠ y) (ok : Vertex.Proper (holeAt G y) p) (a : Sight G x y u) :
    q u = q x ↔ p u ≠ p x := by
  obtain ⟨v,w,vn,wn,c⟩ := a
  exact corner_flip l.toRing l.cycle e.input e.output e.returns c
    (ok ⟨xy,vn,c.1⟩) (ok ⟨xy,wn,c.2.1⟩)

variable [Finite W]

theorem Lap.route (e : Lap G x z p q) : Vertex.Route (holeAt G x) p q := by
  have ok := e.input
  obtain ⟨s,r,f,rfl⟩ := e.steps
  clear e
  have h : Vertex.Route (holeAt G x) p (s ∘ r) := by
    induction s using Equiv.Perm.swap_induction_on with
    | one => exact f.route
    | swap_mul o u v _ ih =>
      exact ih.trans (Port.Dual.swap_route (Vertex.route_proper ok ih) u v)
  exact h.trans (Moment.isolated (G := G) (I := (· = x)) (u := x) rfl (s ∘ r) (p x))

theorem common {H K : SimpleGraph W} (sub : H ≤ K) (ok : Vertex.Proper K p)
    (r : Vertex.Route K p q) : Vertex.Route H p q :=
  Vertex.restrict id (fun _ _ h => sub h) ok r

omit [Finite W] in
theorem pair_left (G : SimpleGraph W) (x y : W) : away2 G x y ≤ holeAt G x := by
  rw [away2,Binary.Restore.swap]
  exact sub _ _

omit [Finite W] in
theorem pair_right (G : SimpleGraph W) (x y : W) : away2 G x y ≤ holeAt G y := sub _ _

end
end FourColor.Augment.Local.Port.Vertex.Tally.Blink
