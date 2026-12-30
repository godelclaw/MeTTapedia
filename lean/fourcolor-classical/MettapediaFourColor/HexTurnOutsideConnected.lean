import MettapediaFourColor.HexTurnGlue

/-!
# Connectivity after removing any independent set
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {D : V → Prop} {l : V → F2}

open SimpleGraphDartRotation Equiv

section Sphere
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (D₀ : Data G) (sph : SphericalSixStarSupply.Sphere G D₀)
local notation "R" => D₀.toRotationSystem

include sph

theorem next_edge (d : G.Dart) : G.Adj d.snd ((R).rho d).snd := by
  let a := d.symm
  let b := (R).phi a
  let c := (R).phi b
  have ab : b = (R).rho d := rfl
  have bc : c.fst = b.snd := (R).vert_rho _
  have ca : c.snd = d.snd := by
    have e : (R).phi c = a := EulerianDartGeometry.triangular R
      (EulerianSphere.ofSimple D₀ sph) a
    exact ((R).vert_rho _).symm.trans (congrArg (R).vertOf e)
  rw [← ab,← bc,← ca]
  exact c.adj.symm

variable (B : V → Prop) (ind : ∀ ⦃x y⦄, G.Adj x y → B x → ¬ B y)
  (P : V → Prop)
  (spread : ∀ ⦃x y⦄, G.Adj x y → ¬ B x → ¬ B y → P x → P y)
include ind spread

theorem around {x u v : V} (bx : B x) (xu : G.Adj x u) (xv : G.Adj x v) :
    P u → P v := by
  let a : G.Dart := ⟨(x,u),xu⟩
  let b : G.Dart := ⟨(x,v),xv⟩
  have orbit : (R).rho.SameCycle a b :=
    (EulerianSphere.ofSimple D₀ sph).cyclic a b rfl
  obtain ⟨n,hn⟩ := orbit.exists_nat_pow_eq
  intro pu
  have all (r : ℕ) : B (((R).rho ^ r) a).fst ∧ P (((R).rho ^ r) a).snd := by
    induction r with
    | zero => exact ⟨bx,pu⟩
    | succ r ih =>
      rw [pow_succ',Perm.mul_apply]
      let e := ((R).rho ^ r) a
      have be : B ((R).rho e).fst :=
        (congrArg B (show ((R).rho e).fst = e.fst from (R).vert_rho e)).mpr ih.1
      exact ⟨be,spread (next_edge D₀ sph e) (ind e.adj ih.1)
        (ind ((R).rho e).adj be) ih.2⟩
  have h := (all n).2
  rw [hn] at h
  exact h

theorem across (x y : V) (free : ¬ B x) (off : ¬ B y) (start : P x) : P y := by
  let live (z : V) := (¬ B z ∧ P z) ∨ (B z ∧ ∃ v, G.Adj z v ∧ P v)
  have carry (v w : V) (e : G.Adj v w) (h : live v) : live w := by
    rcases h with ⟨o,h⟩|⟨b,t,f,h⟩
    · by_cases b : B w
      · exact .inr ⟨b,v,e.symm,h⟩
      exact .inl ⟨b,spread e o b h⟩
    exact .inl ⟨ind e b,around D₀ sph B ind P spread b f e h⟩
  have join : Relation.ReflTransGen G.Adj x y :=
    (G.reachable_iff_reflTransGen x y).mp (sph.connected.preconnected x y)
  have run (z : V) (walk : Relation.ReflTransGen G.Adj x z) : live z := by
    induction walk with
    | refl => exact .inl ⟨free,start⟩
    | tail _ e ih => exact carry _ _ e ih
  exact ((run _ join).resolve_right (fun m => off m.1)).2

end Sphere

end
end FourColor.HexTurn.Net
