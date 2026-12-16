import Mettapedia.Combinatorics.WitnessRigidity.TableElimination

/-!
# Computing the closure of a set of Hamming layers

The only finite linear systems used by the algorithm are those
on the compressed grids. It suffices to do the arithmetic in the
prime field, even for an infinite extension.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LayerClosure

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {n d j q : ℕ} {E : Set ℕ} {f : Finset ι → K}

namespace Grid

def volume : Grid → ℕ
  | slot _ a => a+1
  | pair g h => g.volume*h.volume

def number : (g : Grid) → g.Index ≃ Fin g.volume
  | slot _ a => Equiv.refl (Fin (a+1))
  | pair g h => (Equiv.prodCongr g.number h.number).trans finProdFinEquiv

theorem volume_eq (g : Grid) : g.volume = g.size := by
  rw [size,Fintype.card_congr g.number,Fintype.card_fin]

theorem volume_bound (p w n : ℕ) : (compress p w n).volume ≤ (n+1)^2 := by
  rw [volume_eq]
  exact compress_bound _ _ _

end Grid

variable (p : ℕ) [Fact p.Prime] (n d : ℕ) (layers : Finset ℕ) (j : ℕ)

def trial (s : ℕ) : Bool :=
  let g := Grid.compress p 1 (n-2*s)
  decide (s ≤ d ∧ s ≤ j ∧ j+s ≤ n ∧ j ∉ layers) &&
    (g.table (ZMod p)).check g.number (d-s)
      (fun i => decide (i = j-s ∨ i+s ∈ layers)) (fun i => if i = j-s then 1 else 0)

def excludes : Bool :=
  (List.range (n+1)).any (trial p n d layers j)

def closureWeights : Finset ℕ :=
  (Finset.range (n+1)).filter fun i => excludes p n d layers i = false

theorem trial_iff (s : ℕ) :
    trial p n d layers j s = true ↔ s ≤ d ∧ s ≤ j ∧ j+s ≤ n ∧
      ConstantTest (box (ZMod p) p (n-2*s)) (d-s) (shift (layers : Set ℕ) s) (j-s) := by
  have he : {i : ℕ | decide (i = j-s ∨ i+s ∈ layers) = true} =
      insert (j-s) (shift (layers : Set ℕ) s) := by ext; simp [shift]
  rw [trial,Bool.and_eq_true,decide_eq_true_eq,Table.check_iff,he,ConstantTest]
  change (_ ∧ _ ∧ _ ∧ _) ∧ _ ↔ _ ∧ _ ∧ _ ∧ (j-s)+s ∉ layers ∧ _
  by_cases b : s ≤ j
  · rw [Nat.sub_add_cancel b]
    simp only [box,and_assoc]
  simp [b]

theorem excludes_iff :
    excludes p n d layers j = true ↔ Witness (ZMod p) p n d (layers : Set ℕ) j := by
  simp only [excludes,List.any_eq_true,List.mem_range,trial_iff,Witness]
  exact exists_congr fun s => ⟨fun h => h.2,fun h => ⟨by omega,h⟩⟩

theorem correct [CharP K p] (x : Finset ι) :
    x.card ∈ closureWeights p (Fintype.card ι) d layers ↔
      x ∈ closure K d {s | s.card ∈ layers} := by
  change _ ↔ x ∈ closure K d {s | s.card ∈ (layers : Set ℕ)}
  rw [closureWeights,mem_filter,mem_range,closure_iff (E := (layers : Set ℕ)) p,
    ← excludes_iff]
  simp [card_le_univ]

end LayerClosure

end Mettapedia.Combinatorics.WitnessRigidity
