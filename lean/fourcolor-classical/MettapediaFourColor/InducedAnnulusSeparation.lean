import MettapediaFourColor.CyclicFacialRings
import MettapediaFourColor.InducedSphericalRotation

/-!
# Native separation after removing a clean triangular annulus

The actual induced rotation inherits plane Euler balance. Two complete
facial rings and the exact removed-dart budget rule out a connected
complement. Ambient paths and the actual frontier then identify its two
components. No favourable shore, cap geometry or colouring is assumed.
-/
namespace FourColor.InducedAnnulusSeparation
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V I : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] (G : SimpleGraph V) (rotation : Data G)
  (s : Finset V) (outer : (G.induce (s : Set V)).Dart)
  (c : Perm I) (root : I) (ring : Bool → I → (G.induce (s : Set V)).Dart)

abbrev data := InducedSphericalRotation.data G rotation s outer

variable
  (distinct : Function.Injective (fun p : Bool × I => ring p.1 p.2))
  (cyclic : ∀ i j, c.SameCycle i j)
  (advance : ∀ side i, (data G rotation s outer).toRotationSystem.phi (ring side i) =
    ring side (c i))
  (returns : ∀ d : (G.induce (s : Set V)).Dart,
    (∀ side i, d ≠ ring side i) →
    (data G rotation s outer).toRotationSystem.phi
      ((data G rotation s outer).toRotationSystem.phi
        ((data G rotation s outer).toRotationSystem.phi d)) = d)

include root distinct cyclic advance returns in
theorem not_connected (sphere : SphericalSixStarSupply.Sphere G rotation)
    (budget : Fintype.card (G.induce (s : Set V)).Dart + 4*Fintype.card I+12 =
      6*Fintype.card ↥s) : ¬ (G.induce (s : Set V)).Connected := by
  intro connected
  have balance := CyclicFacialRings.face_balance (data G rotation s outer).toRotationSystem
    c root ring distinct cyclic advance returns
  have euler := InducedSphericalRotation.euler G rotation s sphere outer connected
  have edges := (data G rotation s outer).toRotationSystem.card_darts_eq_twice_card_edges
  change Fintype.card (G.induce (s : Set V)).Dart =
    2*Fintype.card (G.induce (s : Set V)).edgeSet at edges
  change Fintype.card (G.induce (s : Set V)).Dart+6 =
    3*Fintype.card (OrbitFace (data G rotation s outer).toRotationSystem)+2*Fintype.card I
    at balance
  dsimp only [data] at balance
  omega

theorem face_sources_reachable (d : (G.induce (s : Set V)).Dart) (n : ℕ) :
    (G.induce (s : Set V)).Reachable d.fst
      (((data G rotation s outer).toRotationSystem.phi^n) d).fst := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    let q := ((data G rotation s outer).toRotationSystem.phi^n) d
    have step : (G.induce (s : Set V)).Adj q.fst
        ((data G rotation s outer).toRotationSystem.phi q).fst := by
      change (G.induce (s : Set V)).Adj q.fst
        ((data G rotation s outer).vertexRotation q.symm).fst
      rw [(data G rotation s outer).vertexRotation_fst]
      exact q.adj
    simpa only [pow_succ',Perm.mul_apply] using ih.trans step.reachable

include cyclic advance in
theorem ring_reachable (side : Bool) (i : I) :
    (G.induce (s : Set V)).Reachable (ring side i).fst (ring side root).fst := by
  obtain ⟨n,last⟩ := (cyclic i root).exists_nat_pow_eq
  have reaches := face_sources_reachable G rotation s outer (ring side i) n
  rwa [CyclicFacialRings.power (data G rotation s outer).toRotationSystem c ring advance,
    last] at reaches

variable (hole : V) (missing : hole ∉ s)
  (frontier : ∀ v ∈ s, ∀ w ∉ s, G.Adj v w → ∃ side i, (ring side i).fst.val = v)

include cyclic advance missing frontier in
theorem every_vertex_reaches_ring (connected : G.Connected) (v : ↥s) :
    ∃ side, (G.induce (s : Set V)).Reachable v (ring side root).fst := by
  have follow {a b : V} (p : G.Walk a b) : b = hole → ∀ live : a ∈ s,
      ∃ side, (G.induce (s : Set V)).Reachable ⟨a,live⟩ (ring side root).fst := by
    induction p with
    | nil => intro same live; exact (missing (same ▸ live)).elim
    | @cons a b z edge tail ih =>
      intro finish live
      by_cases next : b ∈ s
      · obtain ⟨side,path⟩ := ih finish next
        exact ⟨side,(show (G.induce (s : Set V)).Adj ⟨a,live⟩ ⟨b,next⟩ from
          edge).reachable.trans path⟩
      · obtain ⟨side,i,same⟩ := frontier a live b next edge
        have equal : (ring side i).fst = (⟨a,live⟩ : ↥s) := Subtype.ext same
        exact ⟨side,equal ▸ ring_reachable G rotation s outer c root ring cyclic advance side i⟩
  obtain ⟨walk⟩ := connected.preconnected v.val hole
  exact follow walk rfl v.property

include cyclic advance missing frontier in
theorem roots_separated (connected : G.Connected)
    (disconnected : ¬ (G.induce (s : Set V)).Connected) :
    ¬ (G.induce (s : Set V)).Reachable (ring false root).fst (ring true root).fst := by
  intro joined
  have all (v : ↥s) : (G.induce (s : Set V)).Reachable v (ring false root).fst := by
    obtain ⟨side,path⟩ := every_vertex_reaches_ring G rotation s outer c root ring cyclic
      advance hole missing frontier connected v
    cases side
    · exact path
    · exact path.trans joined.symm
  apply disconnected
  exact {nonempty := ⟨(ring false root).fst⟩
         preconnected := fun v w => (all v).trans (all w).symm}

include cyclic advance missing frontier in
theorem exact_components (connected : G.Connected) (v w : ↥s) :
    (G.induce (s : Set V)).Reachable v w ↔
      ∃ side, (G.induce (s : Set V)).Reachable v (ring side root).fst ∧
        (G.induce (s : Set V)).Reachable w (ring side root).fst := by
  constructor
  · intro path
    obtain ⟨side,finish⟩ := every_vertex_reaches_ring G rotation s outer c root ring cyclic
      advance hole missing frontier connected w
    exact ⟨side,path.trans finish,finish⟩
  · rintro ⟨side,first,last⟩
    exact first.trans last.symm

end
end FourColor.InducedAnnulusSeparation
