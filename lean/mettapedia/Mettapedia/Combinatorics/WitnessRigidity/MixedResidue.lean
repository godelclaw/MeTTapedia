import Mettapedia.Combinatorics.WitnessRigidity.MixedSpan

/-!
# Reducing minimum rank to the case of zero vertical squares
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mixed
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord Mettapedia.Combinatorics.WitnessRigidity.NormalSpace Twins Detach
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}
  {α β : Form Y} {k l : I}
variable [Fintype I]

theorem shorten (p : Test d L B) {S : Finset I} (q : ∀ i ∈ S, quietAt L B i) :
    Test d (L.comp (pad S)) (B.compl₁₂ (pad S) (pad S)) := by
  refine ⟨short_sep p.sep S,?_⟩
  intro x g
  let c : Word I := fun i => if h : i ∉ S then x ⟨i,h⟩ else (0,1)
  have s : signs c := by
    intro i
    by_cases h : i ∈ S
    · simp [c,h]
    simpa [c,h] using g ⟨i,h⟩
  have e : cut S c = x := by funext j; simp [cut,c,j.property]
  obtain ⟨u,T,ind,r,k⟩ := rigidity d L B p.sep c s (p.cap c s)
  let J := (jacobian L B c).rangeRestrict
  let w (j : Rest S) := (select u (radial J c) (vertical J) j).val
  let U := Submodule.span F (Set.range w)
  have cols (j : I) (n : j ∉ S) : A L B c j ∈ U ∧ D L B c j ∈ U := by
    exact span_rest ind r k (fun i a => (q i a c s).imp (fun z => Subtype.ext z)
      (fun z => Subtype.ext z)) n
  have t : (jacobian (L.comp (pad S)) (B.compl₁₂ (pad S) (pad S)) x).range ≤ U := by
    rintro _ ⟨z,rfl⟩
    rw [← e,derivative p.sep q]
    exact span_padded s cols z
  let _ : FiniteDimensional F U := FiniteDimensional.span_of_finite F (Set.finite_range w)
  exact (Submodule.finrank_mono t).trans (finrank_range_le_card w)

theorem residue (p : Test d L B) :
    let S := inactive L B
    let l := L.comp (pad S)
    let b := B.compl₁₂ (pad S) (pad S)
    Test d l b ∧ (∀ j, E b j j = 0) ∧ (∀ j, ∃ c, signs c ∧ ∃ k, Link (D l b c) j k) ∧
      (eval d L B '' {x | legal x}).ncard = 2 ^ (S.card + (flats B S).card) *
        (eval d l b '' {x | legal x}).ncard := by
  intro S l b
  have t : Test d l b := shorten p (fun _ m => inactive_iff.mp m)
  obtain ⟨_,u,f⟩ := reduced p.sep
  have z (j : Rest S) : E b j j = 0 := by
    by_contra n
    obtain ⟨c,s,a,r⟩ := u j
    exact (Mixed.quiet t n c s).elim a r
  refine ⟨t,z,?_,f⟩
  intro j
  obtain ⟨c,s,a,r⟩ := u j
  exact ⟨c,s,(t.pattern s).match_of_both j a r⟩

end Mettapedia.Combinatorics.WitnessRigidity.Mixed
