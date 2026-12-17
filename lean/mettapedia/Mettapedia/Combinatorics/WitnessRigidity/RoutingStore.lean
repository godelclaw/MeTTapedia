import Mettapedia.Combinatorics.WitnessRigidity.RoutingSystem
import Mettapedia.Combinatorics.WitnessRigidity.RoutingHall

/-!
# Exact reconstruction on sparse binary data

A matching chooses a slot for each nonzero group. The payload at that
slot is the requested data. At a single query the decoder reads only
the row's selectors and one bit of each candidate slot.
-/

open Finset Function
namespace Mettapedia.Combinatorics.WitnessRigidity.Routing

open Lift
variable {G B D L : Type*} [Fintype D] [DecidableEq D] {f : G → D → L} {n : ℕ}

def weight {I : Type*} [Fintype I] (v : Vec I) := #(univ.filter fun i => v i ≠ 0)

def Stores (f : G → D → L) (v : Vec (G × B)) : Prop :=
  ∃ z, Admissible z ∧ decode f z = v

theorem Routes.store (r : Routes f n)
    (s : Finset G) (small : #s ≤ n) (v : Vec (G × B))
    (bit : ∀ i, Bit (v i)) (off : ∀ g ∉ s, ∀ j, v (g,j) = 0) : Stores f v := by
  classical
  obtain ⟨a,inj⟩ := r s small
  let slot (i : s) := f i (a i)
  let word (i : s) (j : B) := v (i.val,j)
  let t (g : G) (d : D) : F := if h : g ∈ s then (if d = a ⟨g,h⟩ then 1 else 0) else 0
  let p := Function.extend slot word (fun _ _ => 0)
  let z : Vec (Aux G B D L) := Sum.elim (Function.uncurry t) (Function.uncurry p)
  have read (g : G) (d : D) : selectBit z g d = t g d := rfl
  have data (l : L) (j : B) : payload z l j = p l j := rfl
  refine ⟨z,⟨?_,?_,?_⟩,?_⟩
  · intro g d
    rw [read]
    unfold t
    split_ifs <;> simp [Bit]
  · intro g d e ne
    rw [read,read]
    unfold t
    split_ifs <;> simp
    exact ne (by grind)
  · intro l j
    rw [data]
    by_cases h : ∃ i, slot i = l
    · obtain ⟨i,rfl⟩ := h
      rw [show p (slot i) = word i from (show Injective slot from inj).extend_apply ..]
      exact bit _
    rw [show p l = (fun _ => 0) from Function.extend_apply' _ _ l h]
    exact .inl rfl
  funext i
  rcases i with ⟨g,j⟩
  by_cases h : g ∈ s
  · have eq : p (slot ⟨g,h⟩) = word ⟨g,h⟩ := (show Injective slot from inj).extend_apply ..
    simpa [decode,read,t,h,data,ite_mul,slot,word] using congrFun eq j
  simp [decode,read,t,h,off g h]

variable [Fintype G] [Fintype B]

theorem Routes.sparse (r : Routes f n) (v : Vec (G × B)) (bit : ∀ i, Bit (v i))
    (small : weight v ≤ n) : Stores f v := by
  classical
  let s := univ.filter fun i => v i ≠ 0
  apply r.store (s.image Prod.fst) (card_image_le.trans small) v bit
  intro g h j
  by_contra ne
  exact h (mem_image.mpr ⟨(g,j),mem_filter.mpr ⟨mem_univ _,ne⟩,rfl⟩)

theorem Routes.complete (r : Routes f n) (x y : Vec (G × B))
    (ok : Valid x y) (small : weight y ≤ n) :
    ∃ z, system f (x,y,z) = 0 := by
  let v : Vec (G × B) := fun i => mark (x i) (y i)
  have le : weight v ≤ weight y := by
    refine card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,?_⟩)
    intro eq
    exact (mem_filter.mp hi).2 (by simp [v,eq,mark_zero])
  obtain ⟨z,a,e⟩ := r.sparse v (fun i => (legal ..).mpr (ok i)) (le.trans small)
  exact ⟨z,(solution ..).mpr ⟨a,fun i => congrFun e.symm i⟩⟩

theorem Routes.project (r : Routes f n) (x y : Vec (G × B)) (small : weight y ≤ n) :
    (∃ z, system f (x,y,z) = 0) ↔ Valid x y :=
  ⟨fun ⟨z,q⟩ => sound _ _ _ z q,fun ok => r.complete _ _ ok small⟩

end Mettapedia.Combinatorics.WitnessRigidity.Routing
