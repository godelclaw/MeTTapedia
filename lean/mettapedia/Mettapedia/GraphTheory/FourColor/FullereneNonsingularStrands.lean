import Mettapedia.GraphTheory.FourColor.RotationNonsingularStrands
import Mettapedia.GraphTheory.FourColor.PairedDartStrands
import Mettapedia.GraphTheory.FourColor.GoertzelV24OrbitFaceCurvatureBulk

/-! # Pentagon-to-pentagon strands supplied by native face geometry

For each edge colour, retain its actual nonsingular source darts. Pair
opposite darts across their original edge and continue through the unique
other selected dart at a hexagon. A pentagon has exactly one selected
dart and is therefore an endpoint. The finite component theorem supplies
a different pentagon in that same whole component.

These strands have unrestricted lengths. Their interaction under a joint
Kempe exchange, useful progress and L₀ repair remain separate obligations.
-/

namespace Mettapedia.GraphTheory.FourColor.FullereneNonsingularStrands

open GoertzelV24FaceOrbitIncidence PhysicalForkCodeFaces
open RotationNonsingularStrands
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrbitFaceCurvatureBulk GoertzelV24HexPathExtraction

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E) (C : RS.EdgeColoring (Fin 3)) (a : Fin 3)

abbrev Dart := {d : RS.D // selected RS C a d}

def alpha (cubic : Cubic3 RS) : Equiv.Perm (Dart RS C a) where
  toFun d := ⟨RS.alpha d,(selected_alpha RS C cubic a d).mpr d.property⟩
  invFun d := ⟨RS.alpha d,(selected_alpha RS C cubic a d).mpr d.property⟩
  left_inv d := Subtype.ext (RS.alpha_involutive d)
  right_inv d := Subtype.ext (RS.alpha_involutive d)

theorem alpha_involutive (cubic : Cubic3 RS) : Function.Involutive (alpha RS C a cubic) :=
  fun d => Subtype.ext (RS.alpha_involutive d)

theorem alpha_fixedFree (cubic : Cubic3 RS) (d : Dart RS C a) : alpha RS C a cubic d ≠ d := by
  intro h
  exact RS.alpha_fixfree d (congrArg Subtype.val h)

def face (d : Dart RS C a) : OrbitFace RS := dartOrbitFace RS d

theorem opposite (cubic : Cubic3 RS) (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided RS)
    (d : Dart RS C a) : face RS C a (alpha RS C a cubic d) ≠ face RS C a d :=
  (two d).symm

/-- Each vertex is one original selected dart. Edge identifiers survive
even when distinct original edges have the same two incident faces. -/
def graph (cubic : Cubic3 RS) : SimpleGraph (Dart RS C a) :=
  PairedDartStrands.graph (alpha RS C a cubic) (alpha_involutive RS C a cubic) (face RS C a)

instance (cubic : Cubic3 RS) : DecidableRel (graph RS C a cubic).Adj :=
  inferInstanceAs (DecidableRel (PairedDartStrands.graph (alpha RS C a cubic)
    (alpha_involutive RS C a cubic) (face RS C a)).Adj)

theorem fibre_card (d : Dart RS C a) :
    (PairedDartStrands.fibre (face RS C a) d).card = degree RS C a (face RS C a d) := by
  have image : (PairedDartStrands.fibre (face RS C a) d).image Subtype.val =
      (orbitFaceDarts RS (face RS C a d)).filter (selected RS C a) := by
    ext x
    simp only [Finset.mem_image,PairedDartStrands.fibre,Finset.mem_filter,
      Finset.mem_univ,true_and,mem_orbitFaceDarts_iff,face]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,y.property⟩
    · rintro ⟨hf,hs⟩
      exact ⟨⟨x,hs⟩,hf,rfl⟩
  unfold degree
  rw [← image,Finset.card_image_of_injective _ Subtype.val_injective]

theorem degree_reading (cubic : Cubic3 RS)
    (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided RS) (d : Dart RS C a) :
    (graph RS C a cubic).degree d = degree RS C a (face RS C a d) := by
  have h := (PairedDartStrands.degree_eq_fibre (alpha RS C a cubic) (alpha_involutive RS C a cubic)
    (alpha_fixedFree RS C a cubic) (face RS C a) (opposite RS C a cubic two) d).trans
      (fibre_card RS C a d)
  simpa only [← SimpleGraph.card_neighborSet_eq_degree,← Nat.card_eq_fintype_card,graph] using h

variable (cubic : Cubic3 RS)
  (small : ∀ f : OrbitFace RS, (orbitFaceDarts RS f).card = 5 ∨ (orbitFaceDarts RS f).card = 6)

include cubic small in
theorem occupied (d : Dart RS C a) :
    (PairedDartStrands.fibre (face RS C a) d).card = 1 ∨
      (PairedDartStrands.fibre (face RS C a) d).card = 2 := by
  rw [fibre_card]
  rcases small (face RS C a d) with five | six
  · exact Or.inl (pentagon_degree RS C cubic _ five a)
  · have alternatives := hexagon_degree RS C cubic _ six a
    have present : d.val ∈ (orbitFaceDarts RS (face RS C a d)).filter (selected RS C a) := by
      exact Finset.mem_filter.mpr ⟨(mem_orbitFaceDarts_iff RS _ _).mpr rfl,d.property⟩
    have positive : 0 < degree RS C a (face RS C a d) := Finset.card_pos.mpr ⟨d.val,present⟩
    exact Or.inr (alternatives.resolve_left (by omega))

abbrev Endpoint := PairedDartStrands.Endpoint (face RS C a)

include cubic small in
theorem endpoint_pentagon (p : Endpoint RS C a) :
    (orbitFaceDarts RS (face RS C a p.val)).card = 5 := by
  have one : degree RS C a (face RS C a p.val) = 1 := by
    rw [← fibre_card]
    exact p.property
  rcases small (face RS C a p.val) with five | six
  · exact five
  · have := hexagon_degree RS C cubic _ six a
    omega

theorem endpoint_face_injective : Function.Injective
    (fun p : Endpoint RS C a => face RS C a p.val) := by
  intro p q same
  have hp : p.val ∈ PairedDartStrands.fibre (face RS C a) p.val := by
    simp [PairedDartStrands.fibre]
  have hq : q.val ∈ PairedDartStrands.fibre (face RS C a) p.val := by
    simp [PairedDartStrands.fibre,same]
  apply Subtype.ext
  exact (Finset.card_le_one.mp (show
    (PairedDartStrands.fibre (face RS C a) p.val).card ≤ 1 by rw [p.property])) _ hp _ hq

include cubic in
theorem pentagon_endpoint (f : OrbitFace RS) (five : (orbitFaceDarts RS f).card = 5) :
    ∃ p : Endpoint RS C a, face RS C a p.val = f := by
  have one := pentagon_degree RS C cubic f five a
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 <
    ((orbitFaceDarts RS f).filter (selected RS C a)).card by
      change 0 < degree RS C a f
      rw [one]
      exact Nat.zero_lt_one)
  obtain ⟨onFace,hs⟩ := Finset.mem_filter.mp hd
  have hf := (mem_orbitFaceDarts_iff RS f d).mp onFace
  let dart : Dart RS C a := ⟨d,hs⟩
  have observed : face RS C a dart = f := hf
  have endpoint : (PairedDartStrands.fibre (face RS C a) dart).card = 1 := by
    rw [fibre_card,observed]
    exact one
  exact ⟨⟨dart,endpoint⟩,observed⟩

include small in
/-- Every prescribed pentagon and edge colour independently supplies a
different pentagon and an actual path of selected original darts. All
degrees are one or two, with no bound on path length. -/
theorem pentagon_supplies_strand
    (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided RS)
    (f : OrbitFace RS) (five : (orbitFaceDarts RS f).card = 5) :
    ∃ p q : Endpoint RS C a,
      face RS C a p.val = f ∧ face RS C a q.val ≠ f ∧
      (orbitFaceDarts RS (face RS C a q.val)).card = 5 ∧
      ∃ path : (graph RS C a cubic).Walk p.val q.val, path.IsPath ∧
        ∀ d ∈ path.support, d ≠ p.val → d ≠ q.val →
          (orbitFaceDarts RS (face RS C a d)).card = 6 := by
  obtain ⟨p,hp⟩ := pentagon_endpoint RS C a cubic f five
  obtain ⟨q,⟨ne,reached⟩,unique⟩ := PairedDartStrands.existsUnique_other
    (alpha RS C a cubic) (alpha_involutive RS C a cubic) (alpha_fixedFree RS C a cubic)
    (face RS C a) (opposite RS C a cubic two) (occupied RS C a cubic small) p
  have different : face RS C a q.val ≠ f := by
    intro same
    exact ne (endpoint_face_injective RS C a (same.trans hp.symm))
  obtain ⟨path,isPath⟩ := reached.exists_isPath
  refine ⟨p,q,hp,different,endpoint_pentagon RS C a cubic small q,path,isPath,?_⟩
  intro d hd notStart notEnd
  rcases small (face RS C a d) with five | six
  · have one := pentagon_degree RS C cubic _ five a
    let r : Endpoint RS C a := ⟨d,(fibre_card RS C a d).trans one⟩
    have different : r ≠ p := fun h => notStart (congrArg Subtype.val h)
    have same : r = q := unique r ⟨different,(path.takeUntil d hd).reachable⟩
    exact (notEnd (congrArg Subtype.val same)).elim
  · exact six

abbrev Pentagon := {f : OrbitFace RS // (orbitFaceDarts RS f).card = 5}

include cubic small in
/-- The endpoint darts are in bijection with the original pentagons. -/
theorem endpoint_equiv_pentagon : Nonempty (Endpoint RS C a ≃ Pentagon RS) := by
  let observe : Endpoint RS C a → Pentagon RS := fun p =>
    ⟨face RS C a p.val,endpoint_pentagon RS C a cubic small p⟩
  have injective : Function.Injective observe := by
    intro p q h
    exact endpoint_face_injective RS C a (congrArg Subtype.val h)
  have surjective : Function.Surjective observe := by
    intro f
    obtain ⟨p,hp⟩ := pentagon_endpoint RS C a cubic f.val f.property
    exact ⟨p,Subtype.ext hp⟩
  exact ⟨Equiv.ofBijective observe ⟨injective,surjective⟩⟩

include cubic small in
/-- Curvature fixes twelve actual endpoints for each edge colour.
The endpoint matching pairs them through their genuine components. -/
theorem endpoint_card_twelve (sphere : OrbitSphericalCubicMapData RS)
    (two : OrbitFacesTwoSided RS) : Nat.card (Endpoint RS C a) = 12 := by
  have simple := orbitFaceBoundarySimple_of_twoSided RS two
  have full : OrbitFaceFullerene RS := by intro f;rw [simple];exact small f
  have count := orbitFaceDefectSet_card_eq_twelve_of_fullerene RS sphere simple full
  have eq : (Finset.univ.filter fun f : OrbitFace RS => (orbitFaceDarts RS f).card = 5) =
      faceDefectSet (orbitFaceBoundary RS) Finset.univ := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_faceDefectSet_iff]
    rw [simple]
    rcases small f with h | h <;> simp [h]
  obtain ⟨equiv⟩ := endpoint_equiv_pentagon RS C a cubic small
  rw [Nat.card_congr equiv,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [eq]
  exact count

end
end Mettapedia.GraphTheory.FourColor.FullereneNonsingularStrands
