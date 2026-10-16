import Mettapedia.GraphTheory.FourColor.KempeDefectFaceBalance
import Mettapedia.GraphTheory.FourColor.PhysicalForkCodeFold
import Mettapedia.GraphTheory.FourColor.GoertzelV24HexFaceRungType
import Mettapedia.GraphTheory.FourColor.RotationSystemEdgeColoring

/-! # Monochromatic nonsingular incidence in the original rotation

Fisk's nonsingular-edge observation is read on literal source darts.
For one fixed edge colour, a pentagonal face has exactly one such dart;
a hexagonal face has zero or two. These are incidence counts, retaining
parallel dual edges. No shortening or successful repair is assumed.
-/

namespace Mettapedia.GraphTheory.FourColor.RotationNonsingularStrands

open Equiv Equiv.Perm
open PhysicalForkCodeFaces PhysicalForkCodeFold GoertzelV24HexFaceRungType
open GoertzelV24FaceOrbitIncidence KempeDefectFaceBalance

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def colourCount {n : Nat} [NeZero n] (w : Fin n → Fin 3) (a : Fin 3) : Nat :=
  (Finset.univ.filter fun i => w i = a ∧ facialDefect w i).card

theorem pentagon_colour_count : ∀ (w : Fin 5 → Fin 3) (a : Fin 3),
    ProperCycle w → colourCount w a = 1 := by
  unfold ProperCycle colourCount facialDefect
  decide +kernel

theorem hexagon_colour_count : ∀ (w : Fin 6 → Fin 3) (a : Fin 3),
    ProperCycle w → colourCount w a = 0 ∨ colourCount w a = 2 := by
  unfold ProperCycle colourCount facialDefect
  decide +kernel

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E) (C : RS.EdgeColoring (Fin 3))

def nonsingular (d : RS.D) : Bool :=
  decide (C (RS.edgeOf (RS.rho (RS.rho d))) ≠
    C (RS.edgeOf (RS.rho (RS.alpha d))))

def selected (a : Fin 3) (d : RS.D) : Prop := C (RS.edgeOf d) = a ∧ nonsingular RS C d

def degree (a : Fin 3) (f : OrbitFace RS) : Nat :=
  ((orbitFaceDarts RS f).filter (selected RS C a)).card

private theorem colours_ne {d e : RS.D} (vertex : RS.vertOf d = RS.vertOf e)
    (edge : RS.edgeOf d ≠ RS.edgeOf e) : C (RS.edgeOf d) ≠ C (RS.edgeOf e) := by
  exact C.valid (RS.edgeAdjacencyGraph_adj_of_mem_incidentEdges edge
    (RS.mem_incidentEdges_iff.mpr ⟨d,rfl,rfl⟩)
    (RS.mem_incidentEdges_iff.mpr ⟨e,rfl,vertex.symm⟩))

private theorem star_colours (cubic : Cubic3 RS) (d : RS.D) :
    C (RS.edgeOf d) ≠ C (RS.edgeOf (RS.rho d)) ∧
    C (RS.edgeOf d) ≠ C (RS.edgeOf (RS.rho (RS.rho d))) ∧
    C (RS.edgeOf (RS.rho d)) ≠ C (RS.edgeOf (RS.rho (RS.rho d))) := by
  refine ⟨colours_ne RS C (RS.vert_rho d).symm (edge_rho_ne cubic d).symm,
    colours_ne RS C ?_ (edge_rho_rho_ne cubic d).symm,
    colours_ne RS C (RS.vert_rho (RS.rho d)).symm (edge_rho_ne cubic (RS.rho d)).symm⟩
  rw [RS.vert_rho,RS.vert_rho]

private theorem opposite_star : ∀ a b c u v : Fin 3,
    a ≠ b → a ≠ c → b ≠ c → a ≠ u → a ≠ v → u ≠ v →
      (c ≠ u ↔ v ≠ b) := by decide +kernel

def orientation (d : RS.D) : Bool := KempeDefectCutLaw.cyclicOrientation
  (C (RS.edgeOf d)) (C (RS.edgeOf (RS.rho d))) (C (RS.edgeOf (RS.rho (RS.rho d))))

/-- The facial predicate is exactly the existing ordered-star defect
observation at the two original endpoints of this source edge. -/
theorem nonsingular_orientation (cubic : Cubic3 RS) (d : RS.D) :
    nonsingular RS C d = (orientation RS C d == orientation RS C (RS.alpha d)) := by
  have left := star_colours RS C cubic d
  have right := star_colours RS C cubic (RS.alpha d)
  simp only [RS.edge_alpha] at right
  have h := KempeDefectCutLaw.cyclicOrientation_shared_edge _ _ _ _ _
    left.1 left.2.1 left.2.2 right.1 right.2.1 right.2.2
  have boolean : Bool.not (C (RS.edgeOf (RS.rho (RS.rho d))) ==
      C (RS.edgeOf (RS.rho (RS.alpha d)))) = nonsingular RS C d := by
    by_cases same : C (RS.edgeOf (RS.rho (RS.rho d))) =
        C (RS.edgeOf (RS.rho (RS.alpha d))) <;> simp [nonsingular,same]
  rw [← boolean]
  simpa only [orientation,RS.edge_alpha] using h.symm

theorem nonsingular_alpha (cubic : Cubic3 RS) (d : RS.D) :
    nonsingular RS C (RS.alpha d) = nonsingular RS C d := by
  have left := star_colours RS C cubic d
  have right := star_colours RS C cubic (RS.alpha d)
  simp only [RS.edge_alpha] at right
  simp only [nonsingular,RS.alpha_involutive]
  apply Bool.decide_congr
  exact (opposite_star _ _ _ _ _ left.1 left.2.1 left.2.2
    right.1 right.2.1 right.2.2).symm

theorem selected_alpha (cubic : Cubic3 RS) (a : Fin 3) (d : RS.D) :
    selected RS C a (RS.alpha d) ↔ selected RS C a d := by
  simp only [selected,RS.edge_alpha,nonsingular_alpha RS C cubic]

section Face
variable (root : RS.D) {n : Nat} [NeZero n]
  (length : (RS.faceOrbit root).card = n)

def faceDart (i : Fin n) : RS.D := faceCycleDart RS root (Fin.cast length.symm i)

omit [NeZero n] in
theorem faceDart_injective : Function.Injective (faceDart RS root length) := by
  intro i j same
  have h : faceCycleDart RS root (Fin.cast length.symm i) =
      faceCycleDart RS root (Fin.cast length.symm j) := same
  exact Fin.ext (congrArg (fun k : Fin (RS.faceOrbit root).card => k.val)
    (faceCycleDart_injective RS root h))

omit [NeZero n] in
theorem faceDart_image : Finset.univ.image (faceDart RS root length) = RS.faceOrbit root := by
  ext d
  constructor
  · intro hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    exact faceCycleDart_mem RS root (Fin.cast length.symm i)
  · intro hd
    obtain ⟨i,hi,_⟩ := existsUnique_faceCycleDart_eq RS root d hd
    exact Finset.mem_image.mpr ⟨Fin.cast length i,Finset.mem_univ _,hi⟩

theorem faceDart_step (i : Fin n) :
    faceDart RS root length (i + 1) = RS.phi (faceDart RS root length i) := by
  have residue : (i + 1).val ≡ i.val + 1 [MOD (RS.faceOrbit root).card] := by
    rw [length]
    simp [Nat.ModEq,Fin.val_add]
  have h := ((faceOrbit_isCycleOn RS root).pow_apply_eq_pow_apply
    (RS.mem_faceOrbit_self root)).mpr residue
  simpa only [faceDart,faceCycleDart,Fin.val_cast,pow_succ',Equiv.Perm.mul_apply] using h

def faceWord : Fin n → Fin 3 := fun i => C (RS.edgeOf (faceDart RS root length i))

theorem faceWord_proper (cubic : Cubic3 RS) :
    ProperCycle (faceWord RS C root length) := by
  intro i
  change C (RS.edgeOf (faceDart RS root length i)) ≠
    C (RS.edgeOf (faceDart RS root length (i + 1)))
  rw [faceDart_step RS root length]
  rw [RotationSystem.phi_apply]
  have h := (star_colours RS C cubic (RS.alpha (faceDart RS root length i))).1
  simpa only [RS.edge_alpha] using h

/-- The local predicate reads the preceding and succeeding original
facial darts, including the actual cyclic wraparound. -/
theorem face_nonsingular (cubic : Cubic3 RS) (i : Fin n) :
    nonsingular RS C (faceDart RS root length i) =
      facialDefect (faceWord RS C root length) i := by
  have previous := faceDart_step RS root length (i - 1)
  rw [sub_add_cancel] at previous
  have rotated := congrArg (fun d => RS.rho (RS.rho d)) previous
  rw [RotationSystem.phi_apply,cubic.cube] at rotated
  have previousEdge : RS.edgeOf (RS.rho (RS.rho (faceDart RS root length i))) =
      RS.edgeOf (faceDart RS root length (i - 1)) := by
    rw [rotated,RS.edge_alpha]
  simp only [nonsingular,facialDefect,faceWord,
    previousEdge,faceDart_step RS root length,RotationSystem.phi_apply]

theorem degree_eq_colourCount (cubic : Cubic3 RS) (a : Fin 3) :
    degree RS C a (dartOrbitFace RS root) = colourCount (faceWord RS C root length) a := by
  unfold degree
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit,← faceDart_image RS root length]
  have filtered : (Finset.univ.image (faceDart RS root length)).filter (selected RS C a) =
      (Finset.univ.filter fun i => selected RS C a (faceDart RS root length i)).image
        (faceDart RS root length) := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨i,rfl⟩,hi⟩;exact ⟨i,hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,rfl⟩,hi⟩
  rw [filtered,Finset.card_image_of_injective _ (faceDart_injective RS root length)]
  unfold colourCount
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,selected,
    face_nonsingular RS C root length cubic,faceWord]

end Face

theorem pentagon_degree (cubic : Cubic3 RS) (f : OrbitFace RS)
    (length : (orbitFaceDarts RS f).card = 5) (a : Fin 3) : degree RS C a f = 1 := by
  obtain ⟨root,rfl⟩ := exists_dartOrbitFace_eq RS f
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at length
  rw [degree_eq_colourCount RS C root length cubic]
  exact pentagon_colour_count _ a (faceWord_proper RS C root length cubic)

theorem hexagon_degree (cubic : Cubic3 RS) (f : OrbitFace RS)
    (length : (orbitFaceDarts RS f).card = 6) (a : Fin 3) :
    degree RS C a f = 0 ∨ degree RS C a f = 2 := by
  obtain ⟨root,rfl⟩ := exists_dartOrbitFace_eq RS f
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at length
  rw [degree_eq_colourCount RS C root length cubic]
  exact hexagon_colour_count _ a (faceWord_proper RS C root length cubic)

end
end Mettapedia.GraphTheory.FourColor.RotationNonsingularStrands
