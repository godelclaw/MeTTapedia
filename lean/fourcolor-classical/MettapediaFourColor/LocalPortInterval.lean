import MettapediaFourColor.LocalPortArc

/-!
# Reading a prescribed exchange as an interval

Name the two gaps after positions i and j. Fix the bit at position
zero to choose one of the two complementary arcs. A global colour
translation realizes this choice even for named colours.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

open RimWord

variable {k : ℕ} [NeZero k] {d : Fin k → G.Dart} {a : Ink} {i j : Fin k}

abbrev between (i j x : Fin k) := (i < x ∧ x ≤ j) ∨ (j < x ∧ x ≤ i)

def interval (w : Word k) (a : Ink) (i j : Fin k) : Word k :=
  fun l => if (i < l ∧ l ≤ j) ∨ (j < l ∧ l ≤ i) then w l + a else w l

abbrev Turn (w : Word k) (a : Ink) (i : Fin k) :=
  bit a (w i) ≠ bit a (w (i+1))

theorem toggle {b : Fin k → F2} (ne : i ≠ j) (seed : b 0 = 0)
    (jumps : ∀ l, b l ≠ b (l + 1) ↔ l = i ∨ l = j) (l : Fin k) :
    b l ≠ 0 ↔ between i j l := by
  induction l using WellFounded.induction (measure (fun t : Fin k => t.val)).wf with
  | _ l ih =>
    by_cases z : l.val = 0
    · have h : l = 0 := Fin.ext z
      simp [h,seed,between]
    let t : Fin k := ⟨l.val-1,by omega⟩
    have lt : t.val < l.val := by simp only [t]; omega
    have step : t+1 = l := by
      apply Fin.ext
      have v : t.val + 1 < k := by omega
      rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,Nat.mod_eq_of_lt v]
      simp only [t]
      omega
    have before := ih t lt
    have e := jumps t
    rw [step] at e
    have both := (show ∀ x y : F2, y ≠ 0 ↔
      (x ≠ 0 ∧ ¬x ≠ y) ∨ (¬x ≠ 0 ∧ x ≠ y) by decide +kernel) (b t) (b l)
    rw [both,e,before]
    unfold between
    have h : t.val + 1 = l.val := by simp only [t]; omega
    omega

include sphere in
theorem Cycle.interval (g : Geometry G) (c : Cycle D u d)
    (ok : Vertex.Proper (disk D u) p) (nz : a ≠ 0) (turn : Turn (word D d p) a i) :
    ∃ j, j ≠ i ∧ Turn (word D d p) a j ∧
      ∃ q, Vertex.Route (disk D u) p q ∧ word D d q = interval (word D d p) a i j := by
  have t (r) : crosses D p a (d r) ↔ Turn (word D d p) a r := by
    unfold crosses
    rw [c.next]
    rfl
  obtain ⟨l,pos,ne,h,b,_,flat,diff⟩ := arc sphere g (c.mem i) ok nz ((t _).mpr turn)
  obtain ⟨j,rfl⟩ := c.onto _ ((on_rim _).mpr pos)
  have different : j ≠ i := fun e => ne (congrArg d e)
  let f (z) := b z + b (outer D (d 0))
  have jumps (r) :
      f (outer D (d r)) ≠ f (outer D (d (r+1))) ↔ r = i ∨ r = j := by
    have eq := diff _ (c.mem r)
    rw [c.next] at eq
    simpa only [f,ne_eq,add_left_inj,c.inj.eq_iff] using eq
  have start : f (outer D (d 0)) = 0 := by
    exact (show ∀ x : F2, x+x = 0 by decide +kernel) _
  have adjust : Vertex.Route (disk D u) p (tint p a f) := by
    apply tint_route ok nz
    intro x y e eq
    exact congrArg (fun z => z + b (outer D (d 0))) (flat e eq)
  refine ⟨j,different,(t _).mp h,_,adjust,?_⟩
  funext r
  have read := toggle (b := fun r => f (outer D (d r))) different.symm start jumps r
  change tint p a f (outer D (d r)) =
    if between i j r then p (outer D (d r)) + a else p (outer D (d r))
  unfold tint
  by_cases z : f (outer D (d r)) = 0
  · rw [ite_eq_left z,ite_eq_right (mt read.mpr (not_not.mpr z))]
  rw [ite_eq_right z,ite_eq_left (read.mp z)]

end
end FourColor.Augment.Local.Port.Dual
