import MettapediaFourColor.ColouredPentagonFilling

/-!
# A saturated hexagonal hole supplies a compatible native ear

The given complete colouring chooses a rainbow ear. Its native flip
leaves a properly coloured pentagon, which supplies its own fan root.
All retained vertices keep exactly the original colours.
-/
namespace FourColor.ColouredHoleBoundary
open Mettapedia.GraphTheory.FourColor EulerianSphere EulerianDartGeometry
open GoertzelV24FaceDualConnectedness Equiv Equiv.Perm FanHoleStar TriangularFlip PolygonHole
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)
  (C : (rotationPrimalGraph R).Coloring (Fin 4))

def Saturated (v : V) : Prop := ∀ c : Fin 3,
  ∃ w, (rotationPrimalGraph R).Adj v w ∧ C w = c.castSucc

include geometry in
theorem rimColour_surjective {n : ℕ} [NeZero n] (d : R.D)
    (arity : degree R (R.vertOf d) = n) (allowed : n = 5 ∨ n = 6)
    (hub : C (R.vertOf d) = 3) (saturated : Saturated R C (R.vertOf d)) :
    Function.Surjective (rimColour (n := n) R C d hub) := by
  intro c
  obtain ⟨w,⟨x,src,dst⟩,colour⟩ := saturated c
  obtain ⟨i,rfl⟩ := hub_dart R d geometry arity allowed x src
  refine ⟨i,Fin.ext ?_⟩
  change (C (R.vertOf (R.alpha (spoke R d i)))).val = c.val
  rw [dst,colour]
  rfl

include geometry in
theorem ear_corners {n : ℕ} [NeZero n] (d : R.D)
    (arity : degree R (R.vertOf d) = n) (allowed : n = 5 ∨ n = 6) (j : Fin n) :
    corner R (spoke R d j) 2 = neighbour R d (j-1) ∧
      corner R (spoke R d j) 3 = neighbour R d (j+1) := by
  have prev : input R (spoke R d j) 2 = spoke R d (j-1) := by
    apply R.rho.injective
    rw [rho_input R _ geometry,rotate R d geometry arity allowed]
    change spoke R d j = spoke R d ((j-1)+1)
    rw [sub_add_cancel]
  constructor
  · change R.vertOf (TriangularFlip.chart R (spoke R d j) 2) = _
    rw [← R.alpha_involutive (TriangularFlip.chart R (spoke R d j) 2)]
    change R.vertOf (R.alpha (input R (spoke R d j) 2)) = _
    rw [prev]
    rfl
  · have next := chart_target R (spoke R d j) geometry 4
    change R.vertOf (R.alpha (R.rho (R.alpha (R.alpha (spoke R d j))))) = _ at next
    rw [R.alpha_involutive,rotate R d geometry arity allowed] at next
    exact next.symm

include geometry in
theorem hexagon_choice (d : R.D) (arity : degree R (R.vertOf d) = 6)
    (simple : SimpleAt R (R.vertOf d)) (hub : C (R.vertOf d) = 3)
    (saturated : Saturated R C (R.vertOf d)) :
    ∃ p : PolygonHole.Program R geometry (R.vertOf d),
      ∃ D : (rotationPrimalGraph p.fill).Coloring (Fin 4), ∀ x, D x = C x.val := by
  obtain ⟨j,ear⟩ := hexagon_ear (rimColour R C d hub)
    (rimColour_proper R geometry C d arity (Or.inr rfl) hub)
    (rimColour_surjective R geometry C d arity (Or.inr rfl) hub saturated)
  let root := spoke R d j
  have source : R.vertOf root = R.vertOf d := spoke_source R d j
  have arity' : degree R (R.vertOf root) = 6 := by rw [source,arity]
  have simple' : SimpleAt R (R.vertOf root) := by rwa [source]
  have corners := supplied_corners R root geometry simple' (by omega)
  have compatible : C (corner R root 2) ≠ C (corner R root 3) := by
    rw [(ear_corners R geometry d arity (Or.inr rfl) j).1,
      (ear_corners R geometry d arity (Or.inr rfl) j).2]
    intro same
    apply ear
    apply Fin.ext
    change (C (neighbour R d (j-1))).val = (C (neighbour R d (j+1))).val
    exact congrArg (fun z : Fin 4 => z.val) same
  let S := earMap R geometry root simple' (by omega)
  let geo := earSphere R geometry root simple' (by omega)
  let C' : (rotationPrimalGraph S).Coloring (Fin 4) := flipColouring R geometry C root corners compatible
  have count : degree S (R.vertOf root) = 5 := by
    have step := flipped_hub_degree R root geometry corners
    change degree S (R.vertOf root) + 1 = _ at step
    omega
  have distinct : SimpleAt S (R.vertOf root) := flipped_hub_simple R root geometry corners simple'
  obtain ⟨next,atHub⟩ := vertex_surjective S geo (R.vertOf d)
  have count' : degree S (S.vertOf next) = 5 := by rw [atHub,←source,count]
  have simple'' : SimpleAt S (S.vertOf next) := by rw [atHub,←source]; exact distinct
  have hub' : C' (S.vertOf next) = 3 := by change C (S.vertOf next) = 3; rw [atHub,hub]
  have choice : ∃ p : PolygonHole.Program S geo (R.vertOf d),
      ∃ D : (rotationPrimalGraph p.fill).Coloring (Fin 4), ∀ x, D x = C' x.val := by
    let P (v : V) : Prop := ∃ p : PolygonHole.Program S geo v,
      ∃ D : (rotationPrimalGraph p.fill).Coloring (Fin 4), ∀ x, D x = C' x.val
    exact Eq.mp (congrArg P atHub) (pentagon_choice S geo C' next count' simple'' hub')
  obtain ⟨p,D,agree⟩ := choice
  let result : PolygonHole.Program R geometry (R.vertOf d) := .ear root source simple' (by omega) p
  refine ⟨result,?_,?_⟩
  · exact D
  · exact agree

end
end FourColor.ColouredHoleBoundary
