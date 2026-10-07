import MettapediaFourColor.StripHighPortExample
import MettapediaFourColor.StripFoldAmbient

/-!
# A literal spherical model of the smaller strip input

The high-port sphere folds core vertices 0--1--4 to one vertex.
Complete adjacency and the quotient correspondence are checked, and its
rotation is a connected spherical triangulation with thirty-seven vertices.
The generic ambient law reads every smaller-map colouring back to the
original induced map with the middle vertex omitted.
This example does not prove class preservation for arbitrary surroundings.
-/

namespace FourColor.StripFoldExample

open Color SimpleGraph TriangleStripAnchors

set_option maxRecDepth 10000

def fold : Fin 39 → Fin 37 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,31,32,33,31,34,35,36]
def preimages : Fin 37 → List (Fin 39) := ![[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23],[24],[25],[26],[27],[28],[29],[30],[31,32,35],[33],[34],[36],[37],[38]]
def star : Fin 37 → List (Fin 37) := ![[1,36,10,18,15],[0,15,2,34,36],[1,15,12,29,3,34],[2,29,14,24,4,32,34],[3,24,5,33,32],[4,24,21,6,33],[5,21,30,7,31,33],[6,30,11,8,31],[7,11,23,9,31],[8,23,10,35,31],[0,36,35,9,23,16,17,18],[7,30,27,16,23,8],[2,15,25,26,22,29],[18,20,19,26,25],[3,29,22,19,20,24],[0,18,25,12,2,1],[10,23,11,27,17],[10,16,27,28,18],[0,10,17,28,20,13,25,15],[13,20,14,22,26],[13,18,28,24,14,19],[5,24,28,30,6],[12,26,19,14,29],[8,11,16,10,9],[3,14,20,28,21,5,4],[12,15,18,13,26],[12,25,13,19,22],[11,30,28,17,16],[17,27,30,21,24,20,18],[2,12,22,14,3],[6,21,28,27,11,7],[6,7,8,9,35,32,33],[3,4,33,31,35,34],[4,5,6,31,32],[1,2,3,32,35,36],[9,10,36,34,32,31],[0,1,34,35,10]]
theorem row_nodup : ∀ v, (star v).Nodup := by decide +kernel
theorem row_symm : ∀ u v, v ∈ star u → u ∈ star v := by decide +kernel
theorem row_loopless : ∀ v, v ∉ star v := by decide +kernel

def reduced : SimpleGraph (Fin 37) where
  Adj u v := v ∈ star u
  symm := ⟨row_symm⟩
  loopless := ⟨row_loopless⟩
instance : DecidableRel reduced.Adj := by unfold reduced; infer_instance

theorem fold_fibre : ∀ x u, fold x = u ↔ x ∈ preimages u := by decide +kernel
theorem fibre_adj : ∀ u v, reduced.Adj u v ↔ u ≠ v ∧
    (preimages u).any (fun x => (preimages v).any
      (fun y => decide (StripHighPortExample.ambient.Adj x y))) = true := by decide +kernel

/-- Complete adjacency, including the exterior, is the literal quotient. -/
theorem reduced_eq : reduced = StripHighPortExample.ambient.map fold := by
  ext u v
  rw [fibre_adj]
  change (_ ∧ _) ↔ u ≠ v ∧ ∃ x y,
    StripHighPortExample.ambient.Adj x y ∧ fold x = u ∧ fold y = v
  simp only [List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨ne,x,hx,y,hy,edge⟩
    exact ⟨ne,x,y,edge,(fold_fibre x u).mpr hx,(fold_fibre y v).mpr hy⟩
  · rintro ⟨ne,x,y,edge,hx,hy⟩
    exact ⟨ne,x,(fold_fibre x u).mp hx,y,(fold_fibre y v).mp hy,edge⟩

def rows : GraphRotationRows.Rows reduced := ⟨star,row_nodup,fun _ _ => Iff.rfl⟩
def rotation := rows.rotation (⟨(0,1),by decide +kernel⟩ : reduced.Dart)
theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic _
def faceStep (p : Fin 37 × Fin 37) := (p.2,rows.next p.2 p.1)
theorem face_check : ∀ u, (star u).all (fun v => decide
    (faceStep (faceStep (faceStep (u,v))) = (u,v))) = true := by decide +kernel
theorem triangular : ExceptionalOverlap.Triangular rotation := by
  intro d
  apply Dart.ext
  change faceStep (faceStep (faceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (face_check d.fst) d.snd d.adj)

def tour : List (Fin 37) := [0,1,2,3,4,5,6,7,8,9,10,16,11,23,11,27,17,18,13,19,14,20,24,21,28,30,28,21,24,20,14,22,12,15,25,26,25,15,12,29,12,22,14,19,13,18,17,27,11,16,10,35,31,32,33,32,34,36,34,32,31,35,10,9,8,7,6,5,4,3,2,1,0]
theorem tour_chain : tour.IsChain reduced.Adj := by decide +kernel
theorem tour_covers : ∀ v, v ∈ tour := by decide +kernel
theorem connected : reduced.Connected := by
  let p := Walk.ofSupport tour (by decide +kernel) tour_chain
  have reach (v : Fin 37) : reduced.Reachable (tour.head (by decide +kernel)) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using tour_covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩
theorem dart_count : Nat.card reduced.Dart = 210 := by rw [rows.dart_count]; decide +kernel
theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance rotation cyclic connected
    (GraphTriangulationEuler.covered connected) triangular).mpr
      (by rw [Nat.card_fin,dart_count])

abbrev Original := StripHighPortExample.ambient
abbrev sourceRead := StripHighPortExample.sourceHom
abbrev sourceInjective := StripHighPortExample.source_injective
abbrev AmbientReduced := StripFoldAmbient.reduced Original sourceRead sourceInjective
abbrev Remaining := StripFoldAmbient.Remaining Original sourceRead
def quotientVertex (v : Remaining) : Fin 37 := fold v.val

theorem quotient_injective : Function.Injective quotientVertex := by
  intro u v same
  apply Subtype.ext
  have hu := u.property
  have hv := v.property
  change u.val ∉ ({32,35} : Finset (Fin 39)) at hu
  change v.val ∉ ({32,35} : Finset (Fin 39)) at hv
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hu hv
  exact (by decide +kernel : ∀ u v : Fin 39, u ≠ 32 → u ≠ 35 → v ≠ 32 → v ≠ 35 →
    fold u = fold v → u = v) u.val v.val hu.1 hu.2 hv.1 hv.2 same

theorem quotient_square : ∀ v : Fin 39,
    quotientVertex (StripFoldAmbient.fold Original sourceRead sourceInjective v) = fold v := by
  decide +kernel

theorem quotient_adj {u v : Remaining} (edge : AmbientReduced.Adj u v) :
    reduced.Adj (quotientVertex u) (quotientVertex v) := by
  rw [reduced_eq]
  obtain ⟨ne,x,y,adj,hx,hy⟩ := edge
  refine ⟨fun same => ne (quotient_injective same),x,y,adj,?_,?_⟩
  · exact (quotient_square x).symm.trans (congrArg quotientVertex hx)
  · exact (quotient_square y).symm.trans (congrArg quotientVertex hy)

theorem quotient_adj_iff (u v : Remaining) :
    reduced.Adj (quotientVertex u) (quotientVertex v) ↔ AmbientReduced.Adj u v := by
  refine ⟨?_,quotient_adj⟩
  intro edge
  rw [reduced_eq] at edge
  obtain ⟨ne,x,y,adj,hx,hy⟩ := edge
  refine ⟨fun same => ne (congrArg quotientVertex same),x,y,adj,?_,?_⟩
  · exact quotient_injective ((quotient_square x).trans hx)
  · exact quotient_injective ((quotient_square y).trans hy)

def representative (u : Fin 37) : Fin 39 := (preimages u).head!
theorem representative_kept : ∀ u, representative u ∉ StripFoldAmbient.deleted Original sourceRead := by
  decide +kernel
theorem fold_representative : ∀ u, fold (representative u) = u := by decide +kernel
theorem quotient_surjective : Function.Surjective quotientVertex := by
  intro u
  exact ⟨⟨representative u,representative_kept u⟩,fold_representative u⟩

noncomputable def quotientIso : AmbientReduced ≃g reduced where
  toEquiv := Equiv.ofBijective quotientVertex ⟨quotient_injective,quotient_surjective⟩
  map_rel_iff' := quotient_adj_iff _ _

/-- A colouring of the actual smaller sphere supplies the generic joint input. -/
def inductionInput (C : reduced.Coloring Color) : AmbientReduced.Coloring Color :=
  .mk (fun v => C (quotientVertex v)) (fun h => C.valid (quotient_adj h))

theorem inductionInput_roundtrip (C : AmbientReduced.Coloring Color) :
    inductionInput (C.comp quotientIso.symm.toHom) = C := by
  ext v
  change C (quotientIso.toEquiv.symm (quotientIso.toEquiv v)) = C v
  rw [Equiv.symm_apply_apply]

def readback (C : reduced.Coloring Color) :
    (StripFoldAmbient.Partial Original sourceRead).Coloring Color :=
  StripFoldAmbient.readback Original sourceRead sourceInjective
    StripHighPortExample.source_covers (inductionInput C)

theorem readback_apply (C : reduced.Coloring Color)
    (v : {v : Fin 39 // v ≠ sourceRead 12}) : readback C v = C (fold v.val) := by
  change C (quotientVertex (StripFoldAmbient.fold Original sourceRead sourceInjective v.val)) = _
  rw [quotient_square]

theorem ambient_strict_size : Fintype.card Remaining + 2 = 39 :=
  StripFoldAmbient.strict_size Original sourceRead sourceInjective

end FourColor.StripFoldExample
