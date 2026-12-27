import MettapediaFourColor.LocalPortParallelSeven
import MettapediaFourColor.LocalPortDeploy
import MettapediaFourColor.LocalPortMomentClass

/-!
# Transfer to shorter perimeters and restore all vertex labels
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open PhysicalKempeBoundary Moment
variable {n : ℕ}

theorem smaller {L : Layout n k} (numbered : Row.Numbered L) (win : Row.Repair L)
    (u : Index n → ℕ) (fits : ∀ i, 0 < u i ∧ u i ≤ L.width i) :
    ∃ r : ℕ, ∃ _nz : NeZero r, ∃ E : Layout n r,
      E.width = u ∧ E.Ordered ∧ Row.Repair E := by
  let r := ∑ i, u i
  have pos : 0 < r := Finset.sum_pos (fun i _ => (fits i).1) Finset.univ_nonempty
  let _ : NeZero r := ⟨pos.ne'⟩
  have f : Row.Fits u r := ⟨fun i => (fits i).1,rfl⟩
  refine ⟨r,inferInstance,Row.shell u r,rfl,Row.ordered f,?_⟩
  apply Row.descend f numbered.fits (fun i => (fits i).2)
  rwa [numbered.eq]

variable {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}

omit [Finite V] in
theorem select (geo : WheelGeometricDomain.Data R) (d : G.Dart) {L : Layout n k}
    (numbered : Row.Numbered L) (win : Row.Repair L)
    (low : ∀ i : Index n, G.degree (petal R d (-i)) ≤ L.width i + 4) :
    ∃ r : ℕ, ∃ _nz : NeZero r, ∃ E : Layout n r,
      (∀ i : Index n, G.degree (petal R d (-i)) = E.width i + 4) ∧ E.Ordered ∧ Row.Repair E := by
  let u := fun i : Index n => G.degree (petal R d (-i)) - 4
  have bot (i : Index n) : 5 ≤ G.degree (petal R d (-i)) := geo.minimum_degree _
  have fit (i) : 0 < u i ∧ u i ≤ L.width i := by
    have := bot i
    have := low i
    unfold u
    omega
  obtain ⟨r,z,E,e,ord,repair⟩ := smaller numbered win u fit
  refine ⟨r,z,E,?_,ord,repair⟩
  intro i
  rw [e]
  exact (Nat.sub_add_cancel (by have := bot i; omega)).symm

omit [G.LocallyFinite] in
/-- Fill the isolated sites of the puncture. Each edit is itself a
whole-component exchange, so the final field lies on the same route. -/
theorem finish {x : V} {p q : V → Ink} (same : ∀ v ∉ core G x, q v = p v) :
    Vertex.Route (puncture G x) p q := by
  classical
  suffices ∀ s : Finset V, (∀ v ∉ s, q v = p v) →
      Vertex.Route (puncture G x) p q by
    let _ := Fintype.ofFinite V
    exact this Finset.univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing q with
  | empty =>
    intro h
    rw [show q = p from funext (fun v => h v (by simp))]
    exact .refl
  | @insert v s hv ih =>
    intro h
    by_cases b : v ∈ core G x
    · have r : Vertex.Route (puncture G x) p (Function.update q v (p v)) := by
        apply ih
        · intro i e
          rw [Function.update_of_ne (show i ≠ v from fun a => e (a.symm ▸ b)),same _ e]
        intro i e
        by_cases eq : i = v
        · simp [eq]
        rw [Function.update_of_ne eq,h _ (by simp [e,eq])]
      have t := Moment.isolated (G := G) (I := fun i => i ∈ core G x) b
        (Function.update q v (p v)) (q v)
      rw [Function.update_idem,Function.update_eq_self] at t
      exact r.trans t
    apply ih same
    intro i e
    by_cases eq : i = v
    · exact eq.symm ▸ same v b
    exact h _ (by simp [e,eq])

end
end FourColor.Augment.Local.Port.Wheel.Parallel
