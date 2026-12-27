import Mettapedia.Combinatorics.WitnessRigidity.FixedWitnessModel

/-!
# A single adversarial offset at each rival proves the exact converse
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
open Finset Priced
open scoped Classical

variable {W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w v : W} {s d t : Finset W} {u : W → ℝ} {x : X} {ε : ℝ}

/-- The cut accepts every context where this rival would be a bad test,
but the relaxed cut still fails somewhere. -/
theorem threshold [Finite X] (live : ∃ x, R w x) (v : W) (p : W → X → ℝ) (ε : ℝ) :
    ∃ b : ℝ, (∀ x, R w x → ¬ Tests R p w v ε x → R v x ∧ gap p w v x ≤ b) ∧
      ¬ ∀ z, R w z → R v z ∧ gap p w v z ≤ b + ε := by
  let _ := Fintype.ofFinite X
  let bad := univ.filter (fun x => R w x ∧ ¬ Tests R p w v ε x)
  by_cases ne : bad.Nonempty
  · obtain ⟨x,hx,maximal⟩ := exists_max_image bad (gap p w v) ne
    have no := (mem_filter.mp hx).2.2
    refine ⟨gap p w v x,fun z hz e => ?_,fun t => no (fun _ => t)⟩
    have usable : R v z := by
      by_contra h
      exact e (fun r => (h r).elim)
    exact ⟨usable,maximal z (mem_filter.mpr ⟨mem_univ _,hz,e⟩)⟩
  obtain ⟨x,hx⟩ := live
  refine ⟨gap p w v x - ε - 1,fun z hz e => ?_,?_⟩
  · exact (ne ⟨z,mem_filter.mpr ⟨mem_univ _,hz,e⟩⟩).elim
  intro t
  linarith [(t x hx).2]

theorem Uniform.joint [Finite X] (h : Uniform R p w d ε)
    (live : ∃ x, R w x) (fresh : w ∉ d) : Joint R p w d ε := by
  choose b cut fail using fun v => threshold live v p ε
  let u := fun v => if v = w then (0 : ℝ) else -b v
  have self : u w = 0 := by simp [u]
  have alt (v) (hv : v ∈ d) : u v = -b v := by
    have ne : v ≠ w := fun e => fresh (e ▸ hv)
    simp [u,ne]
  by_contra no
  have a : Adaptive R p w d u := by
    intro x hx
    have missing : ¬ ∀ v ∈ d, Tests R p w v ε x := fun t => no ⟨x,hx,t⟩
    push Not at missing
    obtain ⟨v,hv,n⟩ := missing
    obtain ⟨r,l⟩ := cut v x hx n
    unfold gap at l
    exact ⟨v,hv,r,by rw [self,alt v hv]; linarith⟩
  obtain ⟨v,hv,e⟩ := h u a
  apply fail v
  intro x hx
  obtain ⟨r,l⟩ := e x hx
  rw [self,alt v hv] at l
  exact ⟨r,by unfold gap; linarith⟩

theorem uniform_iff [Finite X] (live : ∃ x, R w x) (fresh : w ∉ d) :
    Uniform R p w d ε ↔ Joint R p w d ε :=
  ⟨fun h => h.joint live fresh,Joint.uniform⟩

end Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
