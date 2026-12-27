import MettapediaFourColor.LocalPortResidueTriangle

/-!
# Lifting a signed pattern to physical edge labels

On a blank triangle the three differences coincide. On a
triangle touching a mark only one difference can be nonzero.
Either way, there is a constant turn. It can be zero during
the construction. Use the linear exactness theorem directly.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {R : RotationSystem V E} {A : V → Prop} {z : R.D → K}
  (geo : EulerianSphere.Geometry R)

private theorem local_turn {a b c : Prop} [Decidable b] [Decidable c]
    (bc : b → ¬c)
    {i j k : K} (x : ¬ (¬a ∧ ¬b) → i = 0) (y : ¬ (¬b ∧ ¬c) → j = 0)
    (w : ¬ (¬c ∧ ¬a) → k = 0)
    (ij : ¬a ∧ ¬b → ¬b ∧ ¬c → j = i)
    (jk : ¬b ∧ ¬c → ¬c ∧ ¬a → k = j) :
    (if c then -i else -j - k) = (if b then -k else -i - j) := by
  by_cases B : b
  · have C := bc B
    have e : j = 0 := y fun h => h.1 B
    simp [B,C,e]
  by_cases C : c
  · have e : j = 0 := y fun h => h.2 C
    simp [B,C,e]
  by_cases A : a
  · have e : i = 0 := x fun h => h.1 A
    have f : k = 0 := w fun h => h.2 A
    simp [B,C,e,f]
  have h := ij ⟨A,B⟩ ⟨B,C⟩
  have t := jk ⟨B,C⟩ ⟨C,A⟩
  simp [B,C,t,h]

include geo in
theorem turns (a : Apart R A) (p : Motion R A z) (d : R.D) :
    turn R A z (R.alpha (R.phi d)) = turn R A z (R.alpha d) := by
  have hb := a (R.phi d)
  have x := p.fixed d
  have y := p.fixed (R.phi d)
  have w := p.fixed (R.phi (R.phi d))
  have s := p.blank d
  have t := p.blank (R.phi d)
  simp only [free,head_eq,third geo] at hb x y w s t
  rw [p.at_corner,p.at_corner,EulerianDartGeometry.triangular R geo]
  exact local_turn hb x y w s t

include geo in
theorem lift_edges (a : Apart R A) (p : Motion R A z) :
    ∃ x : E → K, ∀ d, x (R.edgeOf (R.rho d)) - x (R.edgeOf d) = turn R A z d := by
  have closed : turn R A z ∈ LinearMap.ker (incidence R).mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext l
    cases l with
    | inl v => exact (atVertex R _ v).trans (balance p.closed v)
    | inr f =>
      obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R f
      have same (e : R.D) (he : e ∈ orbitFaceDarts R (dartOrbitFace R d)) :
          turn R A z (R.alpha e) = turn R A z (R.alpha d) := by
        have cycle : R.phi.SameCycle d e := by
          rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at he
          exact (Finset.mem_filter.mp he).2
        obtain ⟨n,rfl⟩ := cycle.exists_nat_pow_eq
        clear he cycle
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,turns geo a p,ih]
      rw [atFace,Finset.sum_congr rfl same,Finset.sum_const,geo.triangles,nsmul_eq_mul]
      rw [show (↑(3 : ℕ) : K) = 0 by decide +kernel,zero_mul,neg_zero]
      rfl
  rw [← exactness R geo] at closed
  obtain ⟨x,hx⟩ := closed
  exact ⟨x,fun d => congrFun hx d⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
