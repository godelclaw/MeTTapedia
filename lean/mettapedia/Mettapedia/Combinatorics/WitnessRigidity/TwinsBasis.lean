import Mettapedia.Combinatorics.WitnessRigidity.TwinsRelation

/-!
# From distinct squares to a full basis
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Twins
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}

theorem column (nz : Chord.square B i ≠ 0) (s : signs c) (q : quiet L B) :
    A L B c i ∈ core B ∧ D L B c i ∈ core B := by
  let U := core B
  have t := radial_sum L B c i
  rw [diagonal_value, neg_neg] at t
  have u := q _ (rise_signs s i 1) i
  have v := q _ (rise_signs s i (-1)) i
  change D L B (rise c i 1) i = 0 ∨ A L B (rise c i 1) i = 0 at u
  change D L B (rise c i (-1)) i = 0 ∨ A L B (rise c i (-1)) i = 0 at v
  rw [rise_D,diagonal_value,one_smul] at u
  rw [rise_D,diagonal_value,neg_one_smul,neg_neg] at v
  rcases (show D L B c i = 0 ∨ A L B c i = 0 from q c s i) with z|z
  · have l := u.resolve_left (by simp [z,nz])
    have r := v.resolve_left (by simp [z,nz])
    rw [l,r,add_zero,add_zero] at t
    rw [t,z]
    exact ⟨square_mem B i,U.zero_mem⟩
  rw [z]
  refine ⟨U.zero_mem,?_⟩
  rcases u with h|h
  · rw [show D L B c i = Chord.square B i from sub_eq_zero.mp (by rwa [sub_eq_add_neg])]
    exact square_mem B i
  rcases v with k|k
  · rw [eq_neg_of_add_eq_zero_left k]
    exact U.neg_mem (square_mem B i)
  exact (nz (by simp [← t,z,h,k])).elim

variable [Fintype I]

theorem basis (p : Test d L B) (nz : ∀ i, Chord.square B i ≠ 0) (q : quiet L B) :
    LinearIndependent F (Chord.square B) := by
  apply (independent_iff p).mpr
  let c := centre (fun _ : I => 0)
  have s : signs c := centre_signs _
  let _ := Submodule.finiteDimensional_of_le (core_le p s)
  obtain ⟨u,h⟩ := transversal (sound d L B p.sep c s)
  let J := (jacobian L B c).rangeRestrict
  let V := select u (radial J c) (vertical J)
  have mem (i : I) : (V i : Y) ∈ core B := by
    have e := column (nz i) s q
    cases t : u i <;> simp only [V,select,t,Bool.false_eq_true,↓reduceIte]
    · exact e.2
    exact e.1
  let a : I → core B := fun i => ⟨_,mem i⟩
  have lin : LinearIndependent F a := by
    apply LinearIndependent.of_comp (core B).subtype
    change LinearIndependent F ((jacobian L B c).range.subtype ∘ V)
    exact h.map' (jacobian L B c).range.subtype (Submodule.ker_subtype _)
  exact le_antisymm (NormalSpace.cap p) lin.fintype_card_le_finrank

theorem distinct (p : Test d L B) (nz : ∀ i, Chord.square B i ≠ 0)
    (inj : Function.Injective (Chord.square B)) : LinearIndependent F (Chord.square B) := by
  apply basis p nz
  intro c s i
  by_contra! h
  obtain ⟨j,l⟩ := (p.pattern s).match_of_both i h.1 h.2
  have g := twins p s l
  simp only [E,diagonal_value,neg_inj,neg_eq_zero] at g
  exact l.diff (inj (((g.resolve_right (not_or.mpr ⟨nz i,nz j⟩))).symm))

theorem independence (p : Test d L B) :
    LinearIndependent F (Chord.square B) ↔
      (∀ i, Chord.square B i ≠ 0) ∧ Function.Injective (Chord.square B) :=
  ⟨fun h => ⟨h.ne_zero,h.injective⟩,fun h => distinct p h.1 h.2⟩

end Mettapedia.Combinatorics.WitnessRigidity.Twins
