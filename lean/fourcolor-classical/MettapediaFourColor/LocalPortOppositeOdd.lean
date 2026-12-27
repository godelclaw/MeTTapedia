import MettapediaFourColor.LocalPortOppositeColour

/-!
# The component of an odd face determines the cover

Each unselected rim has even length. If the opposite-tip graph
disconnects, the choice between a component and its complement
is therefore settled by any odd face in the component.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}

namespace Opposite

open GoertzelV24FaceDualConnectedness RotationConservedFacePotential

include sphere in
theorem crossing (a : A x) (b : ¬ A y) :
    ∃ l : G.Dart, A (left D l) ∧ ¬ A (outer D l) := by
  by_contra! no
  let k := fun i : Face D => if A i then unitBit else (0 : Ink)
  have read (l : G.Dart) : k (left D l) + k (outer D l) = 0 := by
    have e : A (left D l) ↔ A (outer D l) := ⟨no l,no l.symm⟩
    rw [ink_zero]
    simp only [k,e]
  have eq := potentials_differ_by_constant D.toRotationSystem
    (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere)
    (orbitFaceInteriorDual_connected _ sphere.spherical.cubic
      sphere.primalConnected sphere.vertexRotationCyclic)
    (fun _ => (0 : Ink)) (p := k) (q := fun _ => 0) read
    (fun l => zero_add _) x y
  have ne : unitBit ≠ 0 := by decide +kernel
  exact ne (by simpa [k,a,b] using eq.symm)

theorem odd_forced (s : Cover D A) (odd : ¬ Even (Dual.rim D x).card) : A x :=
  Classical.byContradiction fun h => odd (even_outside s h)

include sphere g in
theorem odd_choice (h : Coherent D A) (a : A x) (b : ¬ A y)
    (odd : ¬ Even (Dual.rim D x).card) : Cover D A := by
  obtain ⟨m,u,v⟩ := crossing sphere a b
  by_cases k : A (tipAt D m)
  · let S := fun u => ¬ A u
    have d : Coherent D S := fun l => not_congr (h l)
    have t := propagate sphere g d (m := m) (.inr (.inl ⟨not_not.mpr u,v,not_not.mpr k⟩))
    exact (odd_forced t odd a).elim
  exact propagate sphere g h (m := m) (.inl ⟨u,v,k⟩)

include sphere g in
theorem odd_component (odd : ¬ Even (Dual.rim D x).card)
    (sep : ¬ (jumps D).Preconnected) : Cover D ((jumps D).Reachable x) := by
  have gap : ∃ y, ¬ (jumps D).Reachable x y := by
    by_contra! all
    exact sep (fun i j => (all i).symm.trans (all j))
  obtain ⟨y,h⟩ := gap
  exact odd_choice sphere g (coherent_component _) (.refl _) h odd

include sphere g in
theorem determined (s : Cover D A) (odd : ¬ Even (Dual.rim D x).card) :
    ∀ y, A y ↔ (jumps D).Reachable x y := by
  obtain ⟨l,e⟩ := exists_dartOrbitFace_eq D.toRotationSystem x
  have mem := odd_forced s odd
  have lmem : A (left D l) := by rw [show left D l = x from e]; exact mem
  have sep : ¬ (jumps D).Preconnected := fun h => split_link s lmem (h _ _)
  have t := odd_component sphere g odd sep
  intro y
  refine ⟨fun a => ?_,fun r => (follows s r).mp mem⟩
  by_contra b
  obtain ⟨n,k⟩ := exists_dartOrbitFace_eq D.toRotationSystem y
  have no : ¬ (jumps D).Reachable x (left D n) :=
    fun r => b (by rw [← show left D n = y from k]; exact r)
  have w := t n
  have z := s n
  have r : A (left D n) := (congrArg A (show left D n = y from k)).mpr a
  have u : (jumps D).Reachable x (outer D n) → A (outer D n) := fun e => (follows s e).mp mem
  have v : (jumps D).Reachable x (tipAt D n) → A (tipAt D n) := fun e => (follows s e).mp mem
  unfold one uniqueOf at w z
  tauto

end Opposite


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
