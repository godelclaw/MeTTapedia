import MettapediaFourColor.LocalContactSupply

/-!
# Gluing facewise cuts on a cubic sphere

Suppose a set of edges cuts each facial walk in the sense that it records
the changes of some bit on that walk. The bits may be chosen separately
for different faces. A path avoiding those edges cannot join the ends of
any of them. A hypothetical bypass gives a conserved field supported on
the bypass and the one crossed edge. Its face potential would have one
uncancelled jump in a sum that vanishes face by face.
-/
namespace FourColor.Augment.Local.FaceCut
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality GoertzelV24BridgelessFaceTwoSided
open RotationConservedFacePotential
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (S : SimpleGraph V)

def bitOn (f : OrbitFace D.toRotationSystem) :=
  ∃ b : V → Prop, ∀ d ∈ orbitFaceDarts D.toRotationSystem f,
    S.Adj d.fst d.snd ↔ ¬ (b d.fst ↔ b d.snd)

def LocalBits := ∀ f, bitOn D S f

theorem cancelOn (p : OrbitFace D.toRotationSystem → Ink)
    (bits : ∀ f, p f ≠ 0 → bitOn D S f) :
    (∑ d : G.Dart, if S.Adj d.fst d.snd then
      p (dartOrbitFace D.toRotationSystem d) else 0) = 0 := by
  let w (d : G.Dart) := if S.Adj d.fst d.snd then p (dartOrbitFace D.toRotationSystem d) else 0
  change (∑ d : G.Dart, w d) = 0
  refine (Finset.sum_fiberwise Finset.univ (dartOrbitFace D.toRotationSystem) w).symm.trans ?_
  apply Finset.sum_eq_zero
  intro f _
  by_cases z : p f = 0
  · apply Finset.sum_eq_zero
    intro d u
    have e : dartOrbitFace D.toRotationSystem d = f := (Finset.mem_filter.mp u).2
    simp [w,e,z]
  obtain ⟨b,h⟩ := bits f z
  let a (d : G.Dart) := if b d.fst then p f else 0
  let U := orbitFaceDarts D.toRotationSystem f
  have shift : (∑ d ∈ U, a (D.toRotationSystem.phi d)) = ∑ d ∈ U, a d := by
    refine Finset.sum_bij (fun d _ => D.toRotationSystem.phi d) ?_
      (fun _ _ _ _ e => D.toRotationSystem.phi.injective e) ?_
      (fun _ _ => rfl)
    · intro d u
      rw [mem_orbitFaceDarts_iff,dartOrbitFace_phi_eq]
      exact (mem_orbitFaceDarts_iff _ _ _).mp u
    intro d u
    refine ⟨D.toRotationSystem.phi.symm d,?_,D.toRotationSystem.phi.apply_symm_apply _⟩
    rw [mem_orbitFaceDarts_iff,
      ← dartOrbitFace_phi_eq D.toRotationSystem (D.toRotationSystem.phi.symm d),
      Equiv.apply_symm_apply]
    exact (mem_orbitFaceDarts_iff _ _ _).mp u
  change (∑ d ∈ U, w d) = 0
  calc
    _ = ∑ d ∈ U, (a d + a (D.toRotationSystem.phi d)) := by
      apply Finset.sum_congr rfl
      intro d u
      have t : (D.toRotationSystem.phi d).fst = d.snd := D.vertexRotation_fst _
      simp only [w,a,t,h d u,(mem_orbitFaceDarts_iff _ _ _).mp u]
      by_cases l : b d.fst <;> by_cases r : b d.snd <;> simp [l,r]
    _ = 0 := by rw [Finset.sum_add_distrib,shift,ink_twice]

theorem cancel (bits : LocalBits D S) (p : OrbitFace D.toRotationSystem → Ink) :
    (∑ d : G.Dart, if S.Adj d.fst d.snd then
      p (dartOrbitFace D.toRotationSystem d) else 0) = 0 :=
  cancelOn D S p (fun f _ => bits f)

private theorem lone (d : G.Dart) (w : G.Dart → Ink) (a : Ink)
    (pair : ∀ u : G.Dart, w u + w u.symm = if u.edge = d.edge then a else 0) :
    (∑ u, w u) = a := by
  let U := (Finset.univ.erase d).erase d.symm
  have rest : (∑ u ∈ U, w u) = 0 := by
    apply Finset.sum_involution (fun u _ => u.symm)
    · intro u h
      rw [pair,ite_eq_right]
      intro z
      rcases (dart_edge_eq_iff _ _).mp z with q|q
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 q
      exact (Finset.mem_erase.mp h).1 q
    · intro u _ _ h
      exact u.adj.ne (congrArg (fun z : G.Dart => z.snd) h)
    · intro u _; exact u.symm_symm
    · intro u h
      simp only [U,Finset.mem_erase,Finset.mem_univ,and_true] at h ⊢
      exact ⟨fun z => h.2 (by simpa using congrArg Dart.symm z),
        fun z => h.1 (by simpa using congrArg Dart.symm z)⟩
  have ne : d.symm ≠ d := fun h => d.adj.ne (congrArg (fun z : G.Dart => z.snd) h)
  rw [← Finset.add_sum_erase _ w (Finset.mem_univ d),
    ← Finset.add_sum_erase _ w (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩),
    rest,add_zero,pair,ite_eq_left rfl]

variable (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

/-- The sum over the marked darts reads a single jump of potential. -/
theorem jump (d : G.Dart) (m : S.Adj d.fst d.snd)
    (p : OrbitFace D.toRotationSystem → Ink)
    (same : ∀ u : G.Dart, S.Adj u.fst u.snd → u.edge ≠ d.edge →
      p (dartOrbitFace D.toRotationSystem u) = p (dartOrbitFace D.toRotationSystem u.symm)) :
    (∑ u : G.Dart, if S.Adj u.fst u.snd then
      p (dartOrbitFace D.toRotationSystem u) else 0) =
      p (dartOrbitFace D.toRotationSystem d) + p (dartOrbitFace D.toRotationSystem d.symm) := by
  apply lone d
  intro u
  by_cases v : S.Adj u.fst u.snd
  · have op : S.Adj u.symm.fst u.symm.snd := v.symm
    rw [ite_eq_left v,ite_eq_left op]
    by_cases z : u.edge = d.edge
    · rw [ite_eq_left z]
      rcases (dart_edge_eq_iff _ _).mp z with rfl|rfl
      · rfl
      rw [Dart.symm_symm,add_comm]
    rw [ite_eq_right z,same u v z,ink_twice]
  have ne : u.edge ≠ d.edge := by
    intro z
    rcases (dart_edge_eq_iff _ _).mp z with rfl|rfl
    · exact v m
    exact v m.symm
  have n : ¬S.Adj u.symm.fst u.symm.snd := fun t => v t.symm
  rw [ite_eq_right v,ite_eq_right n,ite_eq_right ne,zero_add]

include sphere in
theorem integrate (g : Geometry G) {l : Sym2 V → Ink} (closed : Boundary G l 0) :
    ∃ p : OrbitFace D.toRotationSystem → Ink, ∀ u : G.Dart, p (dartOrbitFace D.toRotationSystem u) +
      p (dartOrbitFace D.toRotationSystem u.symm) = l s(u.fst,u.snd) := by
  have c := MinimalSingletonContract.conserved_of_graph_flow D (fun e => l e.val)
    (graph_boundary g closed)
  exact exists_facePotential D.toRotationSystem
    (BridgelessSphericalCubicMapData.orbitFacesTwoSided D.toRotationSystem sphere)
    (orbitFaceInteriorDual_connected D.toRotationSystem sphere.spherical.cubic
      sphere.primalConnected sphere.vertexRotationCyclic)
    sphere.primalConnected sphere.spherical.euler (fun e => l e.val) c

include sphere in
theorem jump_field (g : Geometry G)
    {x y : V} (e : G.Adj x y) (path : (G \ S).Reachable x y) :
    ∃ p : OrbitFace D.toRotationSystem → Ink, ∀ u : G.Dart, S.Adj u.fst u.snd →
      (p (dartOrbitFace D.toRotationSystem u) = p (dartOrbitFace D.toRotationSystem u.symm)
        ↔ u.edge ≠ s(x,y)) := by
  let a : Ink := (0,1)
  obtain ⟨k,t⟩ := thread_of_reachable g (H := G \ S) (fun _ _ h => h.1) a path
  have closed : Boundary G (k + pulse x y a) 0 := by
    have q := t.ends.add (pulse_boundary g e a)
    have z : pin x a + pin y a + (pin x a + pin y a) = 0 := funext fun _ => ink_twice _
    rwa [z] at q
  obtain ⟨p,hp⟩ := integrate D sphere g closed
  have off (i j : V) (l : S.Adj i j) : k s(i, j) = 0 :=
    (t.support i j).resolve_right (fun b => b.2.1.2 l)
  refine ⟨p,fun u t => ?_⟩
  rw [← ink_zero,hp,Pi.add_apply,off _ _ t,zero_add,pulse]
  have ne : a ≠ 0 := by decide +kernel
  change _ ↔ s(u.fst,u.snd) ≠ s(x,y)
  split
  next h => exact iff_of_false ne (fun q => q h)
  next h => exact iff_of_true rfl h

include sphere in
theorem separates (g : Geometry G) (bits : LocalBits D S)
    {x y : V} (e : G.Adj x y) (m : S.Adj x y) :
    ¬ (G \ S).Reachable x y := by
  intro path
  obtain ⟨p,hp⟩ := jump_field D S sphere g e path
  let d : G.Dart := ⟨(x,y),e⟩
  have h := jump D S d m p (fun u t => (hp u t).mpr)
  rw [cancel D S bits,eq_comm,ink_zero] at h
  exact (hp d m).mp h rfl

end
end FourColor.Augment.Local.FaceCut
