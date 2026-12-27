import Mettapedia.Combinatorics.WitnessRigidity.FixedWitnessAdditive

/-!
# The exact simultaneous test for infinite and unbounded continuation spaces
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
open Finset Priced
open scoped Classical

variable {W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w v : W} {s d t : Finset W} {u : W → ℝ} {x : X} {ε : ℝ}

/-- Either a comparison exceeds any prescribed finite cap or the same
continuation approximates the worst comparison. -/
def Approx (R : W → X → Prop) (p : W → X → ℝ) (w : W) (d : Finset W) (ε : ℝ) :=
  ∀ B δ : ℝ, ε < δ → ∃ x, R w x ∧ ∀ v ∈ d, R v x →
    B < gap p w v x ∨ Tests R p w v δ x

theorem Intersection.approx (h : Intersection R p w d ε) (live : ∃ x, R w x) :
    Approx R p w d ε := by
  intro B δ gt
  have one (v : W) : ∃ b : ℝ,
      (∃ z, R w z ∧ (R v z → b + ε < gap p w v z)) ∧
      ∀ x, R w x → R v x → b < gap p w v x → B < gap p w v x ∨ Tests R p w v δ x := by
    by_cases sep : ∃ z, R w z ∧ (R v z → B + ε < gap p w v z)
    · exact ⟨B,sep,fun _ _ _ l => .inl l⟩
    push Not at sep
    let A : Set ℝ := {r | ∃ z, R w z ∧ r = gap p w v z}
    have ne : A.Nonempty := ⟨_,live.choose,live.choose_spec,rfl⟩
    have bd : BddAbove A := ⟨B+ε,by
      rintro _ ⟨z,hz,rfl⟩
      exact (sep z hz).2⟩
    obtain ⟨_,⟨z,hz,rfl⟩,high⟩ := exists_lt_of_lt_csSup ne
      (show sSup A - δ + ε < sSup A by linarith)
    refine ⟨sSup A - δ,⟨z,hz,fun _ => high⟩,fun x _ _ l => .inr ?_⟩
    intro _ y hy
    have ub : gap p w v y ≤ sSup A := le_csSup bd ⟨y,hy,rfl⟩
    exact ⟨(sep y hy).1,by linarith⟩
  choose b separate force using one
  obtain ⟨x,hx,t⟩ := h b (fun v _ => separate v)
  exact ⟨x,hx,fun v hv r => force v x hx r (t v hv r)⟩

theorem Approx.intersection (h : Approx R p w d ε) : Intersection R p w d ε := by
  apply Intersection.closed
  intro δ gt b separate
  obtain ⟨B,hB⟩ := ((d.finite_toSet).image b).bddAbove
  obtain ⟨x,hx,t⟩ := h B δ gt
  refine ⟨x,hx,fun v hv r => ?_⟩
  rcases t v hv r with high | ok
  · exact lt_of_le_of_lt (hB ⟨v,hv,rfl⟩) high
  obtain ⟨z,hz,f⟩ := separate v hv
  obtain ⟨s,l⟩ := ok r z hz
  linarith [f s]

theorem approximate_iff (live : ∃ x, R w x) (fresh : w ∉ d) :
    Uniform R p w d ε ↔ Approx R p w d ε :=
  ⟨fun h => (h.intersection fresh).approx live,fun h => h.intersection.uniform⟩

end Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
