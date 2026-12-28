import Mettapedia.Combinatorics.WitnessRigidity.SkipEdgeInduced

/-!
# Releasing all clean edges is a stable choice
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipEdge
open Finset CrossMass CrossRead SkipLaw SkipTrace
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable {H K : Finset (I × I)} {p q : I × I} {O : Bits I → Finset I}
variable [Fintype I]

def excluded (H : Finset (I × I)) :=
  (univ : Finset I).filter fun i => ∀ p ∈ H, ¬ Incident p i

def freeze (G : I → I → Prop) (H : Finset (I × I))
    (O : Bits I → Finset I) (x : Bits I) :=
  excluded (released G H O x)

theorem excluded_iff : i ∉ excluded K ↔ ∃ p ∈ K, Incident p i := by
  simp [excluded]

theorem endpoints (hp : p ∈ K) : p.1 ∉ excluded K ∧ p.2 ∉ excluded K :=
  ⟨excluded_iff.mpr ⟨p,hp,Or.inl rfl⟩,excluded_iff.mpr ⟨p,hp,Or.inr rfl⟩⟩

theorem frozen_outer (G : I → I → Prop) (H : Finset (I × I))
    (O : Bits I → Finset I) (x : Bits I) : O x ⊆ freeze G H O x := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,fun p hp he => ?_⟩
  obtain ⟨_,hl,hr,_⟩ := mem_filter.mp hp
  rcases he with rfl|rfl
  · contradiction
  · contradiction

theorem Induced.release (h : Induced G H) (ho : Stable O)
    (hx : Agrees z x (freeze G H O z)) :
    released G H O x = released G H O z := by
  have he := ho z x fun _ hi => hx _ (frozen_outer _ _ _ _ hi)
  apply filter_congr
  intro p hp
  have hc : Clean G x p ↔ Clean G z p := by
    refine forall_congr' fun i => forall_congr' fun j =>
      forall_congr' fun hi => forall_congr' fun hg => forall_congr' fun hn => ?_
    have hj : j ∈ freeze G H O z :=
      mem_filter.mpr ⟨mem_univ _,fun q hq => h.ext hp hi hg hn q (mem_filter.mp hq).1⟩
    rw [hx _ hj]
  rw [hc,he]

theorem Induced.stable (h : Induced G H) (ho : Stable O) :
    Stable (freeze G H O) := fun _ _ he => congrArg excluded (h.release ho he)

omit [Fintype I] in
theorem Induced.freePart (h : Induced G H) (O : Bits I → Finset I) (x : Bits I) :
    Induced G (SkipEdge.released G H O x) :=
  h.sub (filter_subset _ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipEdge
