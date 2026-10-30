import MettapediaFourColor.EulerianDartGeometry
import Mettapedia.GraphTheory.FourColor.PermutationFirstReturnRestriction

/-!
# Native deletion of paired darts

Deleting an edge retains neither of its darts. Every retained vertex uses
the first return of its original cyclic rotation. Vertices and edges are
the surviving original labels; parallel edges are not identified.

The construction is loopless and has faithful cyclic vertex fibres.
Triangularity, connectedness and Euler balance must still be supplied for
the particular deleted patch.
-/

namespace FourColor.EulerianDartDeletion

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24OrderedCutFaceReturnProfile
open GoertzelV24SeamFaceArc PermutationFirstReturnRestriction EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (keep : R.D → Prop)
  (closed : ∀ d, keep d → keep (R.alpha d))

abbrev Dart := {d : R.D // keep d}
abbrev Vertex := {v : V // ∃ d : R.D, keep d ∧ R.vertOf d = v}
abbrev Edge := {e : E // ∃ d : R.D, keep d ∧ R.edgeOf d = e}

def vertex (d : Dart R keep) : Vertex R keep := ⟨R.vertOf d.val,d.val,d.property,rfl⟩
def edgeLabel (d : Dart R keep) : Edge R keep := ⟨R.edgeOf d.val,d.val,d.property,rfl⟩

def edge : Perm (Dart R keep) where
  toFun d := ⟨R.alpha d.val,closed d.val d.property⟩
  invFun d := ⟨R.alpha d.val,closed d.val d.property⟩
  left_inv d := Subtype.ext (R.alpha_involutive d.val)
  right_inv d := Subtype.ext (R.alpha_involutive d.val)

omit closed in
theorem vertex_pow (n : ℕ) (d : R.D) : R.vertOf ((R.rho ^ n) d) = R.vertOf d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Perm.mul_apply,R.vert_rho,ih]

omit closed in
theorem vertex_next (d : Dart R keep) :
    vertex R keep (nextHitPerm R.rho keep d) = vertex R keep d := by
  apply Subtype.ext
  exact vertex_pow R _ _

theorem edge_fibre (d : Dart R keep) :
    (Finset.univ.filter fun e : Dart R keep => edgeLabel R keep e = edgeLabel R keep d) =
      {d,edge R keep closed d} := by
  ext e
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro same
    have labels : R.edgeOf e.val = R.edgeOf d.val := congrArg Subtype.val same
    rcases R.edge_fiber_two_cases rfl labels with equal | equal
    · exact Or.inl (Subtype.ext equal)
    · exact Or.inr (Subtype.ext equal)
  · rintro (rfl | rfl)
    · rfl
    · exact Subtype.ext (R.edge_alpha d.val)

def rotation (outer : Dart R keep) : RotationSystem (Vertex R keep) (Edge R keep) where
  D := Dart R keep
  edgeOf := edgeLabel R keep
  vertOf := vertex R keep
  alpha := edge R keep closed
  rho := nextHitPerm R.rho keep
  alpha_involutive d := Subtype.ext (R.alpha_involutive d.val)
  alpha_fixfree d same := R.alpha_fixfree d.val (congrArg Subtype.val same)
  edge_alpha d := Subtype.ext (R.edge_alpha d.val)
  edge_fiber_two e := by
    obtain ⟨d,hd,he⟩ := e.property
    let source : Dart R keep := ⟨d,hd⟩
    have label : edgeLabel R keep source = e := Subtype.ext he
    rw [← label,edge_fibre R keep closed]
    exact Finset.card_pair (fun same => R.alpha_fixfree d
      (congrArg Subtype.val same).symm)
  vert_rho := vertex_next R keep
  outer := outer
  no_self_loops d same := R.no_self_loops d.val (congrArg Subtype.val same)

theorem cyclic (geometry : Geometry R) (outer : Dart R keep) :
    VertexRotationCyclic (rotation R keep closed outer) := by
  intro d e same
  apply (nextHitPerm_sameCycle_iff R.rho keep d e).mpr
  exact geometry.cyclic d.val e.val (congrArg Subtype.val same)

/-- A surviving edge has precisely its original endpoint labels. -/
theorem adjacency (outer : Dart R keep) (u v : Vertex R keep) :
    (rotationPrimalGraph (rotation R keep closed outer)).Adj u v ↔
      ∃ d : R.D, keep d ∧ R.vertOf d = u.val ∧ R.vertOf (R.alpha d) = v.val := by
  constructor
  · rintro ⟨d,src,dst⟩
    exact ⟨d.val,d.property,congrArg Subtype.val src,congrArg Subtype.val dst⟩
  · rintro ⟨d,hd,src,dst⟩
    exact ⟨⟨d,hd⟩,Subtype.ext src,Subtype.ext dst⟩

/-- Any deleted dart makes the native induction measure strictly smaller. -/
theorem strict_darts (outer : Dart R keep) (removed : R.D) (missing : ¬ keep removed) :
    Fintype.card (rotation R keep closed outer).D < Fintype.card R.D :=
  Fintype.card_subtype_lt (x := removed) missing

omit closed in
/-- Degrees are counted on retained dart occurrences, so this formula
continues to distinguish all parallel edges. -/
theorem degree_eq (outer : Dart R keep)
    (closed : ∀ d, keep d → keep (R.alpha d)) (v : Vertex R keep) :
    degree (rotation R keep closed outer) v =
      (Finset.univ.filter fun d : R.D => keep d ∧ R.vertOf d = v.val).card := by
  unfold degree RotationSystem.dartsAt
  apply Finset.card_bij (fun d _ => d.val)
  · intro d hd
    have equal : vertex R keep d = v := (Finset.mem_filter.mp hd).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.property,congrArg Subtype.val equal⟩
  · intro a _ b _ same
    exact Subtype.ext same
  · intro d hd
    obtain ⟨_,hk,hv⟩ := Finset.mem_filter.mp hd
    refine ⟨⟨d,hk⟩,?_,rfl⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,Subtype.ext hv⟩

end
end FourColor.EulerianDartDeletion
