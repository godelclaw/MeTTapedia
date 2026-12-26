import MettapediaFourColor.LocalPortBarrierTutte

/-!
# Odd faces force monochromatic darts

Count incidences with oriented faces. Every pentagon requires a
monochromatic dart, regardless of how its neighbours are coloured.
At a marked hexagon the matching barrier would spend four more.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)
open GoertzelV24OrbitFaceCyclicOrder
variable {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

def same (K : SimpleGraph V) [DecidableRel K.Adj] (T : Finset V) :=
  Finset.univ.filter (fun d : K.Dart => d.fst ∈ T ↔ d.snd ∈ T)

@[simp] theorem mem_same {d : K.Dart} : d ∈ same K S ↔ (d.fst ∈ S ↔ d.snd ∈ S) := by
  simp [same]

theorem same_count (K : SimpleGraph V) [DecidableRel K.Adj] (S : Finset V) :
    (same K S).card + 2 * cost K S = Fintype.card K.Dart := by
  have all : same K S ∪ (exits K S ∪ exits K Sᶜ) = Finset.univ := by
    ext d
    simp only [Finset.mem_union,mem_same,mem_exits,Finset.mem_compl,Finset.mem_univ]
    tauto
  have sep : Disjoint (same K S) (exits K S ∪ exits K Sᶜ) := by
    apply Finset.disjoint_left.mpr
    simp only [Finset.mem_union,mem_same,mem_exits,Finset.mem_compl]
    tauto
  have sep' : Disjoint (exits K S) (exits K Sᶜ) := by
    apply Finset.disjoint_left.mpr
    intro d i j
    exact Finset.mem_compl.mp (mem_exits.mp j).1 (mem_exits.mp i).1
  apply_fun Finset.card at all
  rw [Finset.card_union_of_disjoint sep,Finset.card_union_of_disjoint sep',
    Finset.card_univ] at all
  change (same K S).card + (cost K S + cost K Sᶜ) = _ at all
  rw [flip,← two_mul] at all
  exact all

theorem pentagon (D : Data K) (S : Finset V)
    (f : OrbitFace D.toRotationSystem) (five : ShortFaces.size D.toRotationSystem f = 5) :
    ∃ d ∈ same K S, dartOrbitFace D.toRotationSystem d = f := by
  let R := D.toRotationSystem
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R f
  have endAt : (R.phi ^ 5) d = d := by
    have t := (phi_isCycleOn_faceOrbit R d).pow_card_apply (R.mem_faceOrbit_self d)
    unfold ShortFaces.size at five
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at five
    rwa [five] at t
  by_contra! h
  have step (u : K.Dart) (here : dartOrbitFace R u = dartOrbitFace R d) :
      ((R.phi u).fst ∈ S ↔ u.fst ∉ S) ∧ dartOrbitFace R (R.phi u) = dartOrbitFace R d := by
    refine ⟨?_,(dartOrbitFace_phi_eq R u).trans here⟩
    have eq : (R.phi u).fst = u.snd := D.vertexRotation_fst _
    rw [eq]
    have no : ¬ (u.fst ∈ S ↔ u.snd ∈ S) := fun m => h u (mem_same.mpr m) here
    tauto
  obtain ⟨a,p⟩ := step d rfl
  obtain ⟨b,q⟩ := step _ p
  obtain ⟨c,r⟩ := step _ q
  obtain ⟨e,t⟩ := step _ r
  have z := (step _ t).1
  change R.phi (R.phi (R.phi (R.phi (R.phi d)))) = d at endAt
  rw [endAt,e,c,b,a] at z
  tauto

include sphere g in
theorem surface_bound (S : Finset V) {A : Finset K.Dart}
    (sameSide : A ⊆ same K S)
    (six : ∀ d ∈ A, ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem d) = 6) :
    12 + A.card ≤ (same K S).card := by
  let R := D.toRotationSystem
  let F := fun d : K.Dart => dartOrbitFace R d
  let T := (same K S).filter (fun d => ShortFaces.size R (F d) = 5)
  have many := ShortFaces.twelve R sphere (Contact.girth D sphere g)
  have cover : Finset.univ.filter (ShortFaces.Good R) ⊆ T.image F := by
    intro f h
    have five := (Finset.mem_filter.mp h).2.1
    obtain ⟨d,i,rfl⟩ := pentagon D S f five
    exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨i,five⟩,rfl⟩
  have atLeast := many.trans ((Finset.card_le_card cover).trans Finset.card_image_le)
  have sep : Disjoint A T := by
    apply Finset.disjoint_left.mpr
    intro d i j
    exact absurd ((six d i).symm.trans (Finset.mem_filter.mp j).2) (by decide)
  have u := Finset.card_le_card (Finset.union_subset sameSide (Finset.filter_subset _ _ :
    T ⊆ same K S))
  rw [Finset.card_union_of_disjoint sep] at u
  omega

include sphere g in
theorem surface_floor (S : Finset V) {A : Finset K.Dart}
    (four : 4 ≤ A.card) (sameSide : A ⊆ same K S)
    (six : ∀ d ∈ A, ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem d) = 6) :
    16 ≤ (same K S).card := by
  have := surface_bound g sphere S sameSide six
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
