import MettapediaFourColor.SphericalTurns
import MettapediaFourColor.SphericalPatchAssembly

/-!
# From Heawood signs to compatible triangle charts

The three nonzero Klein differences name the edges. Each chart has
one corner at zero and the other corners at the two incident names.
Agreement of the differences permits translation of whole charts.
-/
namespace FourColor.HeawoodAssembly

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere SphericalTurns SphericalPatchAssembly

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

def name (i : K) : Color :=
  if i = 0 then .c1 else if i = 1 then .c2 else .c3

theorem nonzero : ∀ i, name i ≠ 0 := by decide +kernel

/-- A common nonzero step goes once around the three edge names. -/
theorem corner : ∀ a b c : K, b - a ≠ 0 → c - b = b - a →
    name a + name c = name b := by decide +kernel

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geo : Geometry R)
local notation "G" => rotationPrimalGraph R

def triangle (d : R.D) (v : V) : Prop :=
  v = R.vertOf d ∨ v = R.vertOf (R.phi d) ∨ v = R.vertOf (R.phi (R.phi d))

private theorem target (d : R.D) : R.vertOf (R.phi d) = R.vertOf (R.alpha d) :=
  R.vert_rho _

include geo in
theorem cover : Covers R (triangle R) := by
  intro f
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R f
  have inside (e : R.D) (same : dartOrbitFace R e = dartOrbitFace R d) :
      triangle R d (R.vertOf e) := by
    have cycle : R.phi.SameCycle d e := (Quotient.eq.mp same).symm
    obtain ⟨n,rfl⟩ := cycle.exists_nat_pow_eq
    suffices (R.phi ^ n) d = d ∨ (R.phi ^ n) d = R.phi d ∨
        (R.phi ^ n) d = R.phi (R.phi d) by
      rcases this with h|h|h <;> simp only [triangle,h] <;> tauto
    clear same cycle
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      rcases ih with h|h|h
      · exact Or.inr (Or.inl (congrArg R.phi h))
      · exact Or.inr (Or.inr (congrArg R.phi h))
      · exact Or.inl ((congrArg R.phi h).trans (EulerianDartGeometry.triangular R geo d))
  refine ⟨d,fun e he => ?_⟩
  have same := (mem_orbitFaceDarts_iff R _ _).mp he
  rw [← target]
  exact ⟨inside e same,inside _ ((dartOrbitFace_phi_eq R e).trans same)⟩

private theorem adjacent (d : R.D) : (G).Adj (R.vertOf d) (R.vertOf (R.phi d)) :=
  ⟨d,rfl,(target R d).symm⟩

include geo in
theorem connected (d : R.D) : ((G).induce {x | triangle R d x}).Connected := by
  let a : {x | triangle R d x} := ⟨R.vertOf d, Or.inl rfl⟩
  have paths (v : {x | triangle R d x}) :
      ((G).induce {x | triangle R d x}).Reachable a v := by
    rcases v with ⟨v,h⟩
    rcases h with rfl|rfl|rfl
    · exact .rfl
    · apply SimpleGraph.Adj.reachable
      exact adjacent R d
    · apply SimpleGraph.Adj.reachable
      change (G).Adj (R.vertOf d) (R.vertOf (R.phi (R.phi d)))
      have e := adjacent R (R.phi (R.phi d))
      rw [EulerianDartGeometry.triangular R geo] at e
      exact e.symm
  let : Nonempty {x | triangle R d x} := ⟨a⟩
  exact ⟨fun x y => (paths x).symm.trans (paths y)⟩

def chart (x : E → K) (d : R.D) (v : V) : Color :=
  if v = R.vertOf d then 0 else
    if v = R.vertOf (R.phi d) then name (x (R.edgeOf d))
    else name (x (R.edgeOf (R.phi (R.phi d))))

variable (simple : Function.Injective R.endpoints) {s : R.D → K} (h : Signing R s)
  (x : E → K) (step : ∀ d, x (R.edgeOf (R.phi d)) - x (R.edgeOf d) = s d)

include geo h step simple in
theorem seam (d e : R.D) (u : triangle R d (R.vertOf e))
    (v : triangle R d (R.vertOf (R.alpha e))) :
    chart R x d (R.vertOf e) + chart R x d (R.vertOf (R.alpha e)) =
      name (x (R.edgeOf e)) := by
  let a := R.vertOf d
  let b := R.vertOf (R.phi d)
  let c := R.vertOf (R.phi (R.phi d))
  have ab : a ≠ b := (adjacent R d).ne
  have bc : b ≠ c := (adjacent R (R.phi d)).ne
  have ca : c ≠ a := by
    have hc := (adjacent R (R.phi (R.phi d))).ne
    rw [EulerianDartGeometry.triangular R geo] at hc
    exact hc
  have names := corner (x (R.edgeOf d)) (x (R.edgeOf (R.phi d)))
    (x (R.edgeOf (R.phi (R.phi d)))) (by rw [step]; exact h.nonzero d)
    (by rw [step,step,h.face])
  let C := chart R x d
  have one : C a = 0 := ite_eq_left rfl
  have two : C b = name (x (R.edgeOf d)) := by
    change (if b = a then 0 else if b = b then _ else _) = _
    rw [ite_eq_right ab.symm, ite_eq_left rfl]
  have three : C c = name (x (R.edgeOf (R.phi (R.phi d)))) := by
    change (if c = a then 0 else if c = b then _ else _) = _
    rw [ite_eq_right ca,ite_eq_right bc.symm]
  have link (p : R.D) (src : R.vertOf e = R.vertOf p)
      (dst : R.vertOf (R.alpha e) = R.vertOf (R.phi p)) :
      R.edgeOf e = R.edgeOf p := by
    apply simple
    rw [R.endpoints_eq_pair_of_mem (R.mem_dartsOn.2 rfl),
      R.endpoints_eq_pair_of_mem (R.mem_dartsOn.2 rfl),src,dst,target]
  have reverse (p : R.D) (src : R.vertOf (R.alpha e) = R.vertOf p)
      (dst : R.vertOf e = R.vertOf (R.phi p)) :
      R.edgeOf e = R.edgeOf p := by
    apply simple
    rw [R.endpoints_eq_pair_of_mem (R.mem_dartsOn.2 rfl),
      R.endpoints_eq_pair_of_mem (R.mem_dartsOn.2 rfl),src,dst,target,Finset.pair_comm]
  change C _ + C _ = _
  change R.vertOf e = a ∨ R.vertOf e = b ∨ R.vertOf e = c at u
  change R.vertOf (R.alpha e) = a ∨ R.vertOf (R.alpha e) = b ∨
    R.vertOf (R.alpha e) = c at v
  have back : R.vertOf (R.phi (R.phi (R.phi d))) = a :=
    congrArg R.vertOf (EulerianDartGeometry.triangular R geo d)
  rcases u with u|u|u <;> rcases v with v|v|v
  all_goals try exact (R.no_self_loops e (u.trans v.symm)).elim
  · rw [link d u v,u,v,one,two,zero_add]
  · rw [reverse _ v (u.trans back.symm),u,v,one,three,zero_add]
  · rw [reverse d v u,u,v,two,one,add_zero]
  · rw [link (R.phi d) u v,u,v,two,three,names]
  · rw [link _ u (v.trans back.symm),u,v,three,one,add_zero]
  · rw [reverse (R.phi d) v u,u,v,three,two,add_comm,names]

include geo simple h in
/-- The colour on each complete triangle is retained up to translation. -/
theorem assemble :
    ∃ (names : E → K) (shift : R.D → Color) (C : (G).Coloring Color),
      (∀ d, names (R.edgeOf (R.phi d)) - names (R.edgeOf d) = s d) ∧
      ∀ d v, triangle R d v → C v = shift d + chart R names d v := by
  obtain ⟨z,hz⟩ := SphericalTurns.integrate R geo h
  have law := seam R geo simple h z hz
  have proper : Proper R (triangle R) (chart R z) := by
    rintro i _ _ ⟨d,rfl,rfl⟩ hi hj same
    have a := law i d hi hj
    rw [same, Color.add_self] at a
    exact nonzero _ a.symm
  have agree : Matches R (triangle R) (chart R z) := by
    rintro i j _ _ ⟨d,rfl,rfl⟩ hi hi' hj hj'
    exact (law i d hi hi').trans (law j d hj hj').symm
  obtain ⟨t,C,charts⟩ := (assembly_iff R geo _ _ (cover R geo)
    (connected R geo) proper).mpr agree
  exact ⟨z,t,C,hz,charts⟩

end
end FourColor.HeawoodAssembly
