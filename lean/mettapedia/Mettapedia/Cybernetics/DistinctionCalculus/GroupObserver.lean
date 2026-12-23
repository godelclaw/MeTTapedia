import Mettapedia.Cybernetics.DistinctionCalculus.PreservationGrade
import Mettapedia.Combinatorics.WitnessRigidity.SensorGradePair

/-!
# From a tolerance to its group observer and back

The diameter of a finite group is the largest dissimilarity of a pair.
Precisely the binary group observers arise in this way. For a general
observer, forgetting all but pair values and then taking diameters gives
its greatest binary minorant.
-/

namespace Mettapedia.Cybernetics.DistinctionCalculus
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset
variable {V : Type*}

private theorem observers_eq (h j : Dissimilarity V) (e : h.birth = j.birth) : h = j := by
  cases h
  cases j
  cases e
  rfl

namespace Tolerance

private def values (a : Tolerance V) (s : Finset V) : Finset ℚ :=
  insert 0 ((s ×ˢ s).image (fun p => a.distance p.1 p.2))

private def diam (a : Tolerance V) (s : Finset V) :=
  (values a s).max' ⟨0,mem_insert_self ..⟩

private theorem diam_le (a : Tolerance V) (s : Finset V) (d : ℚ) (hd : 0 ≤ d)
    (bound : ∀ x ∈ s, ∀ y ∈ s, a.distance x y ≤ d) : diam a s ≤ d := by
  apply max'_le
  intro v hv
  rcases mem_insert.mp hv with rfl | h
  · exact hd
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  exact bound _ hx _ hy

private theorem le_diam (a : Tolerance V) {s : Finset V} {x y : V} (hx : x ∈ s) (hy : y ∈ s) :
    a.distance x y ≤ diam a s :=
  le_max' (values a s) (a.distance x y) (by
    unfold values
    exact mem_insert_of_mem (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩))

private theorem zero_le_diam (a : Tolerance V) (s : Finset V) : 0 ≤ diam a s :=
  le_max' _ _ (mem_insert_self ..)

def diameter (a : Tolerance V) : Dissimilarity V where
  birth := diam a
  nonneg := zero_le_diam a
  bounded s := diam_le a s 1 zero_le_one fun _ _ _ _ => a.distance_bounded _ _
  mono := fun _ t sub => diam_le a _ _ (zero_le_diam a t)
    fun _ hx _ hy => le_diam a (sub hx) (sub hy)
  small s tiny := by
    refine le_antisymm (diam_le a _ _ le_rfl ?_) (zero_le_diam ..)
    intro x hx y hy
    rw [card_le_one.mp tiny x hx y hy,distance_self]

theorem diameter_le (a : Tolerance V) (s : Finset V) (d : ℚ) (hd : 0 ≤ d) :
    a.diameter.birth s ≤ d ↔ ∀ x ∈ s, ∀ y ∈ s, a.distance x y ≤ d :=
  ⟨fun h _ hx _ hy => (le_diam a hx hy).trans h,diam_le a s d hd⟩

variable [DecidableEq V]

@[simp] theorem diameter_edge (a : Tolerance V) (x y : V) :
    a.diameter.edge x y = a.distance x y := by
  refine le_antisymm (diam_le _ _ _ (a.distance_nonnegative ..) ?_)
    (le_diam _ (by simp) (by simp))
  intro i hi j hj
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    first | exact le_rfl | exact (distance_symm ..).le |
      rw [distance_self]; exact a.distance_nonnegative ..

omit [DecidableEq V] in
theorem binary_diameter (a : Tolerance V) : a.diameter.Binary := by
  classical
  apply (Dissimilarity.binary_iff _).mpr
  intro s d hd pairs
  simpa only [a.diameter_le s d hd,diameter_edge] using pairs

/-- The existing distinction calculus observer induced by a group law. -/
def ofGroups (g : Dissimilarity V) : Tolerance V where
  similarity x y := 1 - g.edge x y
  nonnegative x y := sub_nonneg.mpr (g.bounded _)
  bounded x y := sub_le_self _ (g.nonneg _)
  reflexive x := by simp
  symmetric x y := by rw [g.edge_symm]

@[simp] theorem ofGroups_distance (g : Dissimilarity V) (x y : V) :
    (ofGroups g).distance x y = g.edge x y := by simp [ofGroups,distance]

theorem diameter_ofGroups (g : Dissimilarity V) :
    (ofGroups g).diameter = g.pairwise := by
  let a := ofGroups g
  have eq : ∀ s, a.diameter.birth s = g.pairwise.birth s := by
    intro s
    apply le_antisymm
    · apply (a.diameter_le _ _ (g.pairwise.nonneg _)).mpr
      intro x hx y hy
      rw [show a = ofGroups g from rfl,ofGroups_distance,← g.pairwise_edge]
      exact g.pairwise.edge_le hx hy
    · apply (Dissimilarity.binary_iff _).mp g.binary_pairwise _ _ (a.diameter.nonneg _)
      intro x hx y hy
      rw [g.pairwise_edge,← ofGroups_distance,← diameter_edge]
      exact a.diameter.edge_le hx hy
  exact observers_eq _ _ (funext eq)

omit [DecidableEq V] in
theorem binary_iff_diameter (g : Dissimilarity V) :
    g.Binary ↔ ∃ a : Tolerance V, g = a.diameter := by
  classical
  constructor
  · intro h
    refine ⟨ofGroups g,?_⟩
    rw [diameter_ofGroups]
    have eq := funext (Dissimilarity.supported_iff.mp h)
    exact observers_eq _ _ eq.symm
  · rintro ⟨a,rfl⟩
    exact a.binary_diameter

end Tolerance
end Mettapedia.Cybernetics.DistinctionCalculus
