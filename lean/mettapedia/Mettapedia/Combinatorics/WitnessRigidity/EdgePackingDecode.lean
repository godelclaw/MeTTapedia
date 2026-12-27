import Mettapedia.Combinatorics.WitnessRigidity.EdgePackingMix

/-!
# A unique sparse row supplies each entry of the dense array
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
open Matrix Finset

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

abbrev Word (I : Type*) := I → Row

def root (r : Word I) : Word I := fun i => anchor (r i)

def source (r c : Word I) : Word I := fun i => pick (r i) (c i)

def index (r : Word I) : I → Tri := fun i => block (r i)

def cross (r c : Word I) : I → Bool := fun i => decide (cell (r i) (c i) = 2)

def change (r c : Word I) := decide (r = source r c ∧ r ≠ root r)

def live (r c : Word I) := ∀ i, cell (r i) (c i) ≠ 0

instance (r c : Word I) : Decidable (live r c) := by unfold live; infer_instance

def sparse (price : (I → Tri) → (I → Bool) → K) : Matrix (Word I) (Word I) K :=
  of (fun r c => if live r c then price (index r) (cross r c) else 0)

omit [Fintype I] [DecidableEq I] in
theorem idempotent (r : Word I) : root (root r) = root r := funext (fun _ => anchor_anchor _)

omit [Fintype I] [DecidableEq I] in
theorem same_group (r c : Word I) : root (source r c) = root r :=
  funext (fun _ => (pick_mem ..).1)

omit [Fintype I] [DecidableEq I] in
theorem selected (r c : Word I) : live (source r c) c := fun _ => (pick_mem ..).2

omit [Fintype I] [DecidableEq I] in
theorem exclusive (r c s : Word I) (e : root s = root r) (h : live s c) : s = source r c :=
  funext (fun i => (unique_pick _ _ _ (congrFun e i) (h i)).symm)

omit [DecidableEq I] in
theorem sparse_apply (price : (I → Tri) → (I → Bool) → K) (r c : Word I) :
    sparse price r c = if live r c then price (index r) (cross r c) else 0 := rfl

theorem decode (price : (I → Tri) → (I → Bool) → K) (u : (I → Tri) → Bool → K)
    (r c : Word I) :
    mix root (fun w => u (index w) false) (fun w => u (index w) true) (sparse price) r c =
      u (index (source r c)) (change r c) *
        price (index (source r c)) (cross (source r c) c) := by
  rw [mix_apply root _ _ _ r (source r c) c (same_group r c)]
  · simp only [sparse_apply,selected,↓reduceIte,change]
    split
    · rename_i h
      rw [decide_eq_true h]
    · rename_i h
      rw [decide_eq_false h]
  intro i e nz
  apply exclusive r c i e
  by_contra no
  simp [sparse_apply,no] at nz

theorem decode_rank (price : (I → Tri) → (I → Bool) → K) (u : (I → Tri) → Bool → K)
    (hu : ∀ b, u b false ≠ 0) (diff : ∀ b, u b true ≠ u b false)
    (B : Matrix (Word I) (Word I) K)
    (h : ∀ r c, B r c = u (index (source r c)) (change r c) *
        price (index (source r c)) (cross (source r c) c)) :
    B.rank = (sparse price).rank := by
  have eq : B = mix root (fun w => u (index w) false) (fun w => u (index w) true)
      (sparse price) := by
    ext r c
    rw [h,decode]
  rw [eq]
  exact mix_rank _ _ _ _ idempotent (fun w => hu _) (fun w => diff _)

end Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
