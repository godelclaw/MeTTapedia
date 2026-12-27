import MettapediaFourColor.LocalPortMeshMinimum

/-!
# Both directions at once

An edge whose two endpoints have the same palette in the dual
should have the opposite palette at both tips. When this holds
the two systems of requests have disjoint domains of action.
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

variable {E T : Finset (Sym2 V)}

def Straddles (D : Data G) (A : Face D → Prop) :=
  ∀ l : G.Dart, (A (left D l) ↔ A (outer D l)) → (A (tipAt D l) ↔ ¬A (left D l))

def sideEdges (D : Data G) (A : Face D → Prop) (a : Face D → F2) :=
  (Finset.univ.filter (fun l : G.Dart => Marked D A a l ∧ ¬A (left D l))).image (·.edge)

theorem sideEdges_at (l : G.Dart) :
    l.edge ∈ sideEdges D A a ↔ Marked D A a l ∧ ¬A (left D l) := by
  constructor
  · intro h
    obtain ⟨m,e,eq⟩ := Finset.mem_image.mp h
    have old := (Finset.mem_filter.mp e).2
    rcases (dart_edge_eq_iff _ _).mp eq with h|h
    · exact h ▸ old
    rw [h] at old
    have h₀ := (marked_iff _ _ _).mp old.1
    exact ⟨(marked_iff _ _ _).mpr ⟨h₀.1.symm,h₀.2.symm⟩,fun p => old.2 (h₀.1.mpr p)⟩
  exact fun h => Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem straddles_other (s : Straddles D A) : Straddles D (fun i => ¬ A i) := by
  intro l eq
  exact not_congr (s l (not_iff_not.mp eq))

include sphere g in
theorem side_choice (u : MinimalMarks D A a) (s : Straddles D A) (d : Sym2 V → F2) :
    ∃ k, SameShift D A k ∧ ∀ l : G.Dart, Marked D A a l → ¬ A (left D l) →
      tips D (a+k) l = d l.edge := by
  have gaps : GapsOn D A a (sideEdges D A a) := by
    intro l mem
    obtain ⟨h,b⟩ := (sideEdges_at _).mp mem
    obtain ⟨e,z⟩ := (marked_iff _ _ _).mp h
    exact ⟨(outside l).mpr ⟨b,fun y => b (e.mpr y)⟩,z⟩
  have flanks : points D A (sideEdges D A a) := by
    intro l mem
    obtain ⟨h,b⟩ := (sideEdges_at _).mp mem
    exact (s l ((marked_iff _ _ _).mp h).1).mpr b
  obtain ⟨k,same,h⟩ := (alternative sphere g gaps flanks a).mp (minimal_fix u gaps) d
  exact ⟨k,same,fun l m n => h l ((sideEdges_at _).mpr ⟨m,n⟩)⟩

def Stays (D : Data G) (A : Face D → Prop) (a b : Face D → F2) :=
  ∀ l, Marked D A b l ↔ Marked D A a l

include sphere g in
theorem joint_choice (u : MinimalMarks D A a) (s : Straddles D A)
    (d : Sym2 V → F2) :
    ∃ b, Stays D A a b ∧ ∀ l, Marked D A a l → tips D b l = d l.edge := by
  obtain ⟨k,o,h⟩ := side_choice sphere g u s d
  obtain ⟨i,p,q⟩ := side_choice sphere g (minimal_other u) (straddles_other s) d
  let b := fun v => if A v then (a+k) v else (a+i) v
  refine ⟨b,?_,?_⟩
  · intro l
    rw [marked_iff,marked_iff]
    apply and_congr_right
    intro eq
    by_cases v : A (left D l)
    · have w := eq.mp v
      simp [b,v,w,o l v w]
    have w : ¬A (outer D l) := fun y => v (eq.mpr y)
    simp [b,v,w,p l v w]
  intro l hit
  have eq := ((marked_iff _ _ _).mp hit).1
  have r := s l eq
  have t := s l.symm eq.symm
  by_cases v : A (left D l)
  · have w := eq.mp v
    have ht : Marked D (fun j => ¬ A j) a l := by
      simpa only [marked_iff,not_iff_not] using hit
    have h₁ : ¬A (tipAt D l) := fun x => (r.mp x) v
    have h₂ : ¬A (tipAt D l.symm) := fun x => (t.mp x) w
    simpa [tips,b,h₁,h₂] using q l ht (not_not.mpr v)
  have h₁ := r.mpr v
  have h₂ := t.mpr (fun x => v (eq.mpr x))
  simpa [tips,b,h₁,h₂] using h l hit v


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
