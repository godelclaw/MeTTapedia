import MettapediaFourColor.LocalPortResidueDisplace

/-!
# Changing the reservation in a prescribed region

One name has fixed membership outside the region. All four names
are free inside. It suffices to check maximal independent extensions,
even though the successful colouring need not use a maximal class.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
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


open Junction.Opposite SphericalTurns



variable {R : Face D → Prop} {b : Ink}

def Agrees (p : Face D → Ink) (R : Face D → Prop) (b : Ink) (A : Face D → Prop) :=
  ∀ x, ¬ R x → (A x ↔ p x = b)

def MaximalHere (p : Face D → Ink) (R : Face D → Prop) (b : Ink) (A : Face D → Prop) :=
  Agrees p R b A ∧ Apart (sphereDual sphere) A ∧
  ∀ S, Agrees p R b S → Apart (sphereDual sphere) S →
    (∀ x, A x → S x) → ∀ x, S x → A x

include sphere in
theorem maximal_here (agree : Agrees p R b A) (a : Apart (sphereDual sphere) A) :
    ∃ B, MaximalHere sphere p R b B ∧ ∀ x, A x → B x := by
  let sets := Finset.univ.filter fun s : Finset (Face D) =>
    Agrees p R b (· ∈ s) ∧ Apart (sphereDual sphere) (· ∈ s) ∧ ∀ x, A x → x ∈ s
  have mem (S : Face D → Prop) (i : Agrees p R b S) (j : Apart (sphereDual sphere) S)
      (k : ∀ x, A x → S x) : Finset.univ.filter S ∈ sets := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using
        (show Agrees p R b S ∧ Apart (sphereDual sphere) S ∧ ∀ x, A x → S x from ⟨i,j,k⟩)⟩
  obtain ⟨s,h,most⟩ := Finset.exists_max_image sets Finset.card ⟨_,mem A agree a fun _ => id⟩
  obtain ⟨one,two,three⟩ := (Finset.mem_filter.mp h).2
  refine ⟨(· ∈ s),⟨one,two,?_⟩,three⟩
  intro S i j k x hx
  have card := most _ (mem S i j (fun y hy => k y (three y hy)))
  have eq : s = Finset.univ.filter S := Finset.eq_of_subset_of_card_le
    (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,k y hy⟩) card
  rw [eq]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩

include sphere in
theorem projection :
    (∃ q, Vertex.Proper (dualGraph D) q ∧ ∀ x, ¬ R x → (q x = b ↔ p x = b)) ↔
      ∃ A, MaximalHere sphere p R b A ∧
        Works (space (sphereDual sphere) A) (demands (sphereDual sphere) A) := by
  constructor
  · rintro ⟨q,h,e⟩
    have a : Apart (sphereDual sphere) (fun x => q x = b) :=
      fun d i j => h (SideBit.link sphere d) (i.trans j.symm)
    obtain ⟨B,m,u⟩ := maximal_here sphere (p := p) (R := R) (b := b) e a
    refine ⟨B,m,(holds_exact sphere m.2.1 b).mp ?_⟩
    exact enlarge sphere (i := b) a m.2.1 u ⟨q,h,fun _ => Iff.rfl⟩
  rintro ⟨A,m,u⟩
  obtain ⟨q,h,e⟩ := (holds_exact sphere m.2.1 b).mpr u
  exact ⟨q,h,fun x hx => (e x).trans (m.1 x hx)⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
