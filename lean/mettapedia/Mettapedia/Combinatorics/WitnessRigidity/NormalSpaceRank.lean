import Mettapedia.Combinatorics.WitnessRigidity.NormalSpaceReduce

/-!
# A rank certificate for the exact form of all legal outputs
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}

variable [Fintype I]

theorem cap (p : Test d L B) : finrank F (core B) ≤ Fintype.card I := by
  have s := centre_signs (I := I) (fun _ => 0)
  exact (Submodule.finrank_mono (core_le p s)).trans (p.cap _ s)

theorem large (p : Test d L B) (h : LinearIndependent F (Chord.square B)) :
    finrank F (core B) = Fintype.card I := by
  have s := centre_signs (I := I) (fun _ => 0)
  let _ := Submodule.finiteDimensional_of_le (core_le p s)
  have e : Submodule.span F (Set.range (Chord.square B)) ≤ core B :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact square_mem B i)
  exact le_antisymm (cap p) ((finrank_span_eq_card h).symm.le.trans (Submodule.finrank_mono e))

theorem classify (p : Test d L B) (t : finrank F (core B) = Fintype.card I) :
    L = 0 ∧ LinearIndependent F (Chord.square B) ∧
      ∃ c, Normal (eval d L B) d (Chord.square B) c := by
  have s := centre_signs (I := I) (fun _ => 0)
  have r := sufficient p t.ge
  let _ := Submodule.finiteDimensional_of_le (r.le.trans (core_le p s))
  exact reduce p (r ▸ t : finrank F (values L B) = Fintype.card I)

theorem count (p : Test d L B) (t : finrank F (core B) = Fintype.card I) :
    (eval d L B '' {x | legal x}).ncard = 2 ^ Fintype.card I := by
  obtain ⟨_,h,_,n⟩ := classify p t
  exact n.exact h

theorem derivative_size (p : Test d L B) (s : signs c) :
    finrank F (jacobian L B c).range = Fintype.card I := by
  obtain ⟨u,h⟩ := transversal (sound d L B p.sep c s)
  exact le_antisymm (p.cap c s) h.fintype_card_le_finrank

theorem independent_iff (p : Test d L B) :
    LinearIndependent F (Chord.square B) ↔ finrank F (core B) = Fintype.card I :=
  ⟨large p,fun h => (classify p h).2.1⟩

theorem value_iff (p : Test d L B) :
    values L B = core B ↔ finrank F (core B) = Fintype.card I := by
  refine ⟨fun e => ?_,fun h => sufficient p h.ge⟩
  have s := centre_signs (I := I) (fun _ => 0)
  have q := (derivative_le L B (centre (fun _ => 0))).trans e.le
  have r := le_antisymm (core_le p s) q
  exact (congrArg (fun U : Submodule F Y => finrank F U) r).trans (derivative_size p s)

theorem range_iff (p : Test d L B) :
    (∀ x y, signs x → signs y → (jacobian L B x).range = (jacobian L B y).range) ↔
      finrank F (core B) = Fintype.card I := by
  constructor
  · intro h
    have s := centre_signs (I := I) (fun _ => 0)
    have r := le_antisymm (value_le (L := L) (B := B) (fun x z => (h _ _ z s).le))
      (derivative_le L B _)
    let _ := Submodule.finiteDimensional_of_le r.le
    have eq := (congrArg (fun U : Submodule F Y => finrank F U) r).trans (derivative_size p s)
    exact large p (reduce p eq).2.1
  intro t x y s h
  have r := sufficient p t.ge
  exact le_antisymm ((derivative_le L B x).trans (r.le.trans (core_le p h)))
    ((derivative_le L B y).trans (r.le.trans (core_le p s)))

end Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
