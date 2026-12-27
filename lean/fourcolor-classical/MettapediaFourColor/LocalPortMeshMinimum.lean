import MettapediaFourColor.LocalPortMeshChoice

/-!
# Reduce the set of gaps while keeping the palette partition

An inclusion minimum among subsets of the original gaps suffices.
Nothing needs to be assumed about gap-free starting assignments.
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

def Marked (D : Data G) (A : Face D → Prop) (a : Face D → F2) (l : G.Dart) :=
  Missing D (paint A a a) l

theorem marked_iff (A : Face D → Prop) (a : Face D → F2) (l : G.Dart) :
    Marked D A a l ↔ (A (left D l) ↔ A (outer D l)) ∧ a (left D l) = a (outer D l) := by
  by_cases u : A (left D l) <;> by_cases v : A (outer D l) <;>
    simp [Marked,Missing,paint,u,v]

def MinimalMarks (D : Data G) (A : Face D → Prop) (a : Face D → F2) :=
  ∀ c, (∀ l, Marked D A c l → Marked D A a l) → ∀ l, Marked D A a l → Marked D A c l

theorem minimize (D : Data G) (A : Face D → Prop) (a : Face D → F2) :
    ∃ c, MinimalMarks D A c ∧ ∀ l, Marked D A c l → Marked D A a l := by
  let S (c : Face D → F2) := Finset.univ.filter (Marked D A c)
  have read (c) (l : G.Dart) : l ∈ S c ↔ Marked D A c l := by simp [S]
  let P (n : ℕ) := ∃ c, S c ⊆ S a ∧ (S c).card = n
  have ex : ∃ n, P n := ⟨_,a,Finset.Subset.refl _,rfl⟩
  obtain ⟨c,sub,card⟩ := Nat.find_spec ex
  refine ⟨c,?_,fun l h => (read a l).mp (sub ((read c l).mpr h))⟩
  intro b ok l h
  have s : S b ⊆ S c := fun i hi => (read c i).mpr (ok i ((read b i).mp hi))
  have sz : (S c).card ≤ (S b).card := card.trans_le (Nat.find_min' ex
    (show P (S b).card from ⟨b,Finset.Subset.trans s sub,rfl⟩))
  apply (read b l).mp
  rw [Finset.eq_of_subset_of_card_le s sz]
  exact (read c l).mpr h

theorem minimal_other (u : MinimalMarks D A a) :
    MinimalMarks D (fun i => ¬ A i) a := by
  have iff (c) (l : G.Dart) : Marked D (fun i => ¬ A i) c l ↔ Marked D A c l := by
    rw [marked_iff,marked_iff,not_iff_not]
  intro c h l w
  exact (iff _ _).mpr (u c (fun i v => (iff _ _).mp (h i ((iff _ _).mpr v))) l
    ((iff _ _).mp w))

theorem minimal_fix (u : MinimalMarks D A a) (h : GapsOn D A a E) :
    ¬ PartialFix D A E a a := by
  rintro ⟨c,⟨m,mem,fixed⟩,free⟩
  let b := fun i => if A i then a i else c i
  have eq : paint A b b = paint A a c := by
    funext i
    by_cases v : A i <;> simp [paint,b,v]
  have hits (l : G.Dart) (w : l.edge ∈ E) : Marked D A a l := by
    obtain ⟨off,d⟩ := h l w
    obtain ⟨x,y⟩ := (outside l).mp off
    exact (marked_iff _ _ _).mpr ⟨iff_of_false x y,d⟩
  apply fixed
  rw [← eq]
  apply u b _ m (hits m mem)
  intro l t
  by_cases w : l.edge ∈ E
  · exact hits l w
  apply (free l w).mp
  rw [← eq]
  exact t


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
