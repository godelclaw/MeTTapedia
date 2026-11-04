import MettapediaFourColor.SphericalParitySelection
import MettapediaFourColor.CyclicFlankSupply

/-!
# The two actual face choices at a corridor turn

An oriented edge can use either of its two incident oriented faces. Their
occupied directions are computed from the original triangular rotation.
Nonconsecutive selected spokes permit a compatible outgoing choice for
either incoming choice, without reflecting an oriented triangular cell.
-/

namespace FourColor.NativeCorridorFlanks

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open SphericalParitySelection EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (rotation : Data G)

def third (d : G.Dart) : V := (rotation.toRotationSystem.phi d).snd

def startDirection (d : G.Dart) (b : Bool) : V :=
  if b then d.snd else third G rotation d

def endDirection (d : G.Dart) (b : Bool) : V :=
  if b then third G rotation d.symm else d.fst

/-- Two directions are distinct and do not border a common incident face. -/
def Separated (v x y : V) : Prop := x ≠ y ∧
  ¬ ∃ d : G.Dart, d.fst = v ∧
    ((d.snd = x ∧ (rotation.vertexRotation d).snd = y) ∨
     (d.snd = y ∧ (rotation.vertexRotation d).snd = x))

variable (sphere : SphericalSixStarSupply.Sphere G rotation)
  (d : G.Dart) {n : ℕ} [NeZero n]
  (arity : G.degree d.fst = n) (allowed : n = 5 ∨ n = 6)

include sphere arity allowed

theorem third_spoke (i : Fin n) :
    third G rotation (FanHoleStar.spoke rotation.toRotationSystem d i) =
      (neighbour G rotation d (i - 1)).val := by
  exact FanHoleStar.back_source rotation.toRotationSystem d
    (EulerianSphere.ofSimple rotation sphere)
    (by rw [EulerianSimpleColouring.degree]; exact arity) allowed i

theorem start_spoke (i : Fin n) (b : Bool) :
    startDirection G rotation (FanHoleStar.spoke rotation.toRotationSystem d i) b =
      (neighbour G rotation d (if b then i else i - 1)).val := by
  cases b
  · exact third_spoke G rotation sphere d arity allowed i
  · rfl

theorem end_reversed_spoke (i : Fin n) (b : Bool) :
    endDirection G rotation (FanHoleStar.spoke rotation.toRotationSystem d i).symm b =
      (neighbour G rotation d (if b then i - 1 else i)).val := by
  cases b
  · rfl
  · simp only [endDirection, ite_true, SimpleGraph.Dart.symm_symm]
    exact third_spoke G rotation sphere d arity allowed i

theorem separated_of_indices (r s : Fin n) (different : s ≠ r)
    (before : s ≠ r - 1) (after : s ≠ r + 1) :
    Separated G rotation d.fst (neighbour G rotation d r).val
      (neighbour G rotation d s).val := by
  have injective : Function.Injective (fun i : Fin n => (neighbour G rotation d i).val) :=
    fun _ _ h => neighbour_injective G rotation sphere d arity allowed (Subtype.ext h)
  have dart_eq (e : G.Dart) (i : Fin n) (source : e.fst = d.fst)
      (target : e.snd = (neighbour G rotation d i).val) :
      e = FanHoleStar.spoke rotation.toRotationSystem d i := by
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · exact source.trans (FanHoleStar.spoke_source rotation.toRotationSystem d i).symm
    · exact target
  have turn (i : Fin n) :
      rotation.vertexRotation (FanHoleStar.spoke rotation.toRotationSystem d i) =
        FanHoleStar.spoke rotation.toRotationSystem d (i + 1) :=
    FanHoleStar.rotate rotation.toRotationSystem d (EulerianSphere.ofSimple rotation sphere)
      (by rw [EulerianSimpleColouring.degree]; exact arity) allowed i
  refine ⟨fun same => different (injective same.symm), ?_⟩
  rintro ⟨e, source, (⟨ex, ey⟩ | ⟨ey, ex⟩)⟩
  · rw [dart_eq e r source ex, turn] at ey
    exact after (injective ey.symm)
  · rw [dart_eq e s source ey, turn] at ex
    have eq : s + 1 = r := injective ex
    apply before
    simpa only [add_sub_cancel_right] using congrArg (fun x : Fin n => x - 1) eq

theorem turn_choice (p q : Fin n) (different : p ≠ q)
    (noTriangle : ¬ G.Adj (neighbour G rotation d p).val
      (neighbour G rotation d q).val) (incoming : Bool) :
    ∃ outgoing : Bool, Separated G rotation d.fst
      (endDirection G rotation (FanHoleStar.spoke rotation.toRotationSystem d p).symm incoming)
      (startDirection G rotation (FanHoleStar.spoke rotation.toRotationSystem d q) outgoing) := by
  have before : p ≠ q - 1 := by
    rintro rfl
    apply noTriangle
    simpa only [link, Equiv.ofBijective_apply, sub_add_cancel] using
      link_consecutive G rotation sphere d arity allowed (q - 1)
  have after : p ≠ q + 1 := by
    rintro rfl
    exact noTriangle (link_consecutive G rotation sphere d arity allowed q).symm
  let r := if incoming then p - 1 else p
  have inc : r = p ∨ r = p - 1 := by cases incoming <;> simp [r]
  have large : 5 ≤ n := by rcases allowed with rfl | rfl <;> decide
  obtain ⟨s, choice, ds, bs, as⟩ :=
    CyclicFlankSupply.path_turn_choice_previous large p q r different before after inc
  have safe := separated_of_indices G rotation sphere d arity allowed r s ds bs as
  rcases choice with rfl | rfl
  · refine ⟨true, ?_⟩
    rwa [end_reversed_spoke G rotation sphere d arity allowed,
      start_spoke G rotation sphere d arity allowed]
  · refine ⟨false, ?_⟩
    rwa [end_reversed_spoke G rotation sphere d arity allowed,
      start_spoke G rotation sphere d arity allowed]

omit d arity allowed in
/-- At an actual junction, every incoming face choice admits an outgoing
face choice. The absence of the shortcut edge is supplied by minimum
parity selection. -/
theorem edge_choice (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (incoming outgoing : G.Dart) (joined : incoming.snd = outgoing.fst)
    (different : incoming.fst ≠ outgoing.snd)
    (noTriangle : ¬ G.Adj incoming.fst outgoing.snd) (a : Bool) :
    ∃ b : Bool, Separated G rotation outgoing.fst
      (endDirection G rotation incoming a) (startDirection G rotation outgoing b) := by
  have localStep (n : ℕ) [NeZero n] (arity : G.degree outgoing.fst = n)
      (allowed : n = 5 ∨ n = 6) : ∃ b : Bool, Separated G rotation outgoing.fst
        (endDirection G rotation incoming a) (startDirection G rotation outgoing b) := by
    let previous : G.neighborSet outgoing.fst := ⟨incoming.fst, by
      rw [← joined]
      exact incoming.adj.symm⟩
    let p := (link G rotation sphere outgoing arity allowed).symm previous
    have value : (neighbour G rotation outgoing p).val = incoming.fst :=
      congrArg Subtype.val ((link G rotation sphere outgoing arity allowed).apply_symm_apply previous)
    have atP : FanHoleStar.spoke rotation.toRotationSystem outgoing p = incoming.symm := by
      apply SimpleGraph.Dart.ext
      apply Prod.ext
      · exact (FanHoleStar.spoke_source rotation.toRotationSystem outgoing p).trans joined.symm
      · exact value
    have atZero : FanHoleStar.spoke rotation.toRotationSystem outgoing (0 : Fin n) = outgoing := by
      simp [FanHoleStar.spoke]
    have unequal : p ≠ 0 := by
      intro same
      rw [same] at value
      exact different value.symm
    have absent : ¬ G.Adj (neighbour G rotation outgoing p).val
        (neighbour G rotation outgoing (0 : Fin n)).val := by
      rw [value]
      exact noTriangle
    obtain ⟨b, safe⟩ := turn_choice G rotation sphere outgoing arity allowed p 0 unequal absent a
    rw [atP, SimpleGraph.Dart.symm_symm, atZero] at safe
    exact ⟨b, safe⟩
  rcases degrees outgoing.fst with five | six
  · exact localStep 5 five (Or.inl rfl)
  · exact localStep 6 six (Or.inr rfl)

end
end FourColor.NativeCorridorFlanks
