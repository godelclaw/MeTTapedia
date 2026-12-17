import Mettapedia.Combinatorics.WitnessRigidity.QuadraticWidth
import Mettapedia.Combinatorics.WitnessRigidity.ColumnWeights

/-!
# Weighted forward recursion on distinct continuations

Any deterministic summary preserving the response to every remaining
input needs at least this many states. On those states two transitions
per state suffice for one step over a commutative semiring.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace QuadraticCut

variable {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommSemiring R]
  {X Y S T x y : Finset ι} {i : ι} {f : Finset ι → F}

def row (f : Finset ι → F) (Y x t : Finset ι) := f (x ∪ t ∩ Y)

theorem lower {B : Type*} [DecidableEq B] {s : Finset ι → B}
    (resp : ∀ x ⊆ X, ∀ z ⊆ X, s x = s z → ∀ y ⊆ Y, f (x ∪ y) = f (z ∪ y)) :
    (continuations f X Y).card ≤ (X.powerset.image s).card :=
  image_bound fun x hx z hz e => funext fun _ =>
    resp x (mem_powerset.mp hx) z (mem_powerset.mp hz) e _ inter_subset_right

def stage (f : Finset ι → F) (w : ι → F → R) (X Y : Finset ι) (s : Finset ι → F) :=
  ∑ x ∈ X.powerset with row f Y x = s, localMass X w x

def low (Y : Finset ι) (s : Finset ι → F) (t : Finset ι) := s (t ∩ Y)
def high (Y : Finset ι) (i : ι) (s : Finset ι → F) (t : Finset ι) := s (insert i (t ∩ Y))

omit [Fintype ι] in
theorem children (f : Finset ι → F) (x Y : Finset ι) (i : ι) :
    low Y (row f (insert i Y) x) = row f Y x ∧
    high Y i (row f (insert i Y) x) = row f Y (insert i x) := by
  have e (t : Finset ι) : t ∩ Y ⊆ insert i Y := inter_subset_right.trans (subset_insert _ _)
  constructor
  · funext t
    rw [low,row,inter_eq_left.mpr (e t)]
    rfl
  · funext t
    rw [high,row,inter_eq_left.mpr (insert_subset (mem_insert_self _ _) (e t)),union_insert,
      row,insert_union]

theorem start (f : Finset ι → F) (w : ι → F → R) (Y : Finset ι) (s : Finset ι → F) :
    stage f w ∅ Y s = if row f Y ∅ = s then 1 else 0 := by
  rw [stage,sum_filter]
  rw [powerset_empty,sum_singleton]
  simp [localMass]

theorem group (f : Finset ι → F) (w : ι → F → R) (X Y : Finset ι)
    (k : (Finset ι → F) → R) :
    ∑ s ∈ continuations f X Y, stage f w X Y s * k s =
      ∑ x ∈ X.powerset, localMass X w x * k (row f Y x) := by
  have m (x) (hx : x ∈ X.powerset) : row f Y x ∈ continuations f X Y :=
    mem_image_of_mem (row f Y) hx
  rw [← sum_fiberwise_of_maps_to m]
  apply sum_congr rfl
  intro s _
  rw [stage,sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

omit [Fintype ι] in
theorem insert_mass (w : ι → F → R) (a : i ∉ X) (b : x ⊆ X) :
    localMass (insert i X) w x = localMass X w x * w i 0 ∧
    localMass (insert i X) w (insert i x) = localMass X w x * w i 1 := by
  have n : i ∉ x := fun h => a (b h)
  have e : localMass X w (insert i x) = localMass X w x := by
    exact prod_congr rfl fun j hj => by
      have ne : j ≠ i := by rintro rfl; contradiction
      simp [bit,ne]
  unfold localMass at e ⊢
  rw [prod_insert a,prod_insert a,e]
  simp [bit,n,mul_comm]

/-- Each state sends its accumulated mass to at most two new states. -/
theorem advance (f : Finset ι → F) (w : ι → F → R) (Y : Finset ι) (a : i ∉ X)
    (r : Finset ι → F) :
    stage f w (insert i X) Y r =
      ∑ s ∈ continuations f X (insert i Y), stage f w X (insert i Y) s *
        ((if low Y s = r then w i 0 else 0) + (if high Y i s = r then w i 1 else 0)) := by
  rw [group,stage,sum_filter,sum_powerset_insert a,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  obtain ⟨e,g⟩ := insert_mass w a (mem_powerset.mp hx)
  rw [e,g,(children f x Y i).1,(children f x Y i).2,mul_add,mul_ite,mul_ite,mul_zero]

def accepted (f : Finset ι → F) (S : Finset ι) :=
  S.powerset.filter fun z => f z ≠ 0

theorem finish (f : Finset ι → F) (w : ι → F → R) (S : Finset ι) :
    (∑ z ∈ accepted f S, localMass S w z) =
      ∑ s ∈ continuations f S ∅, stage f w S ∅ s * (if s ∅ ≠ 0 then 1 else 0) := by
  rw [group,accepted,sum_filter]
  exact sum_congr rfl fun z _ => by simp [row,mul_ite]

end QuadraticCut

end Mettapedia.Combinatorics.WitnessRigidity
