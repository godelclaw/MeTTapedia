import Mettapedia.Combinatorics.WitnessRigidity.SignRankRepresentation

/-!
# The differences of legal values form a subspace
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SignRank
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord Mettapedia.Combinatorics.WitnessRigidity.NormalSpace Twins Detach
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {S : Finset I} {s : I → F} {i j : I}

theorem full (h : ∀ i ∈ S, s i ≠ 0) (w : Code S) :
    ∃ x y, legal x ∧ legal y ∧ encode S s x - encode S s y = w := by
  have g (i : I) := differences (decide (i ∈ S)) (s i)
    (fun p => h i (of_decide_eq_true p)) (atSite S w i)
    (by intro p; simp [atSite,of_decide_eq_false p])
  choose x y a t r using g
  refine ⟨x,y,a,t,ext_code fun i => ?_⟩
  rw [read_sub,read_encode,read_encode,r]

/-- Every legal difference can also be realized, up to sign, across
verdicts. Both descriptions are exact in the original output space. -/
theorem difference_space [Fintype I] (p : Test d L B) :
    let P := eval d L B
    ∃ U : Submodule F Y, finrank F U = Fintype.card I + (flats B univ).card ∧
      (∀ w, w ∈ U ↔ ∃ x y, legal x ∧ legal y ∧ P x - P y = w) ∧
      (∀ w ∈ U, w ≠ 0 → ∃ x y, legal x ∧ ¬legal y ∧ (P x-P y = w ∨ P x-P y = -w)) := by
  intro P
  obtain ⟨s,T,h,inj,r⟩ := representation p
  let S := flats B univ
  have a (x y : Word I) : P x - P y = T (encode S s x - encode S s y) := by
    unfold P
    rw [r,r,map_sub]
    abel
  refine ⟨T.range,?_,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj inj]
    simp only [Code,finrank_prod,finrank_pi,Fintype.card_coe]
  · intro w
    constructor
    · rintro ⟨t,rfl⟩
      obtain ⟨x,y,b,c,e⟩ := full h t
      exact ⟨x,y,b,c,by rw [a,e]⟩
    rintro ⟨x,y,_,_,rfl⟩
    exact ⟨_,(a x y).symm⟩
  · rintro _ ⟨t,rfl⟩ n
    obtain ⟨x,y,b,c,e⟩ := across h t (fun g => n (by rw [g,map_zero]))
    refine ⟨x,y,b,c,?_⟩
    rcases e with e|e
    · exact .inl (by rw [a,e])
    exact .inr (by rw [a,e,map_neg])

end Mettapedia.Combinatorics.WitnessRigidity.SignRank
