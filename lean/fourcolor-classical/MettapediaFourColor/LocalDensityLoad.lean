import MettapediaFourColor.LocalDensityReceipt

/-!
# Counting the available endpoints

Each matched vertex distributes two units. If only one of its
neighbours is free it sends both there. A free vertex seeing two
such payments relays a unit to its remaining neighbour.
-/
namespace FourColor.Augment.Local.Density
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {p q : V → F2} {x y z v w r s t : V}

def load (G : SimpleGraph V) (p : V → F2) (x : V) : ℕ :=
  if twicePaid G p x then 2 else if busy G p x ∨ bad G p x then 1 else 0

def flow (G : SimpleGraph V) (p : V → F2) (x y : V) : ℕ :=
  if G.Adj x y ∧ Free (req G p) y then load G p x else 0

theorem twicePaid.busy' (k : twicePaid G p x) : busy G p x := by
  obtain ⟨_,e⟩ := k
  exact e.left

theorem light (k : ¬twicePaid G p x) : load G p x ≤ 1 := by
  unfold load
  split_ifs <;> omega

theorem free_load (f : Free (req G p) x) :
    load G p x = if bad G p x then 1 else 0 := by
  have b := clear.mp f
  simp [load,b,show ¬twicePaid G p x from fun k => b k.busy']

variable [Fintype V] [DecidableRel G.Adj]

theorem total {f : V → ℕ} (g : Geometry G)
    (a : G.Adj x y) (b : G.Adj x z) (c : G.Adj x w)
    (ab : y ≠ z) (ac : y ≠ w) (bc : z ≠ w) :
    (∑ i, if G.Adj x i then f i else 0) = f y + f z + f w := by
  classical
  have eq : G.neighborFinset x = {y,z,w} := by
    apply Finset.eq_of_subset_of_card_le _ _ |>.symm
    · simp [Finset.insert_subset_iff,a,b,c]
    rw [card_neighborFinset_eq_degree,g.cubic]
    simp [ab,ac,bc]
  have re : Finset.univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
  rw [← Finset.sum_filter,re,eq]
  simp [ab,ac,bc,add_assoc]

theorem arm_side (g : Geometry G) (u : Peak G p) (h : Fork G p x y z v)
    (a : G.Adj x w) (c : w ≠ y) (d : w ≠ z) :
    load G p z + load G p w ≤ 1 + load G p x := by
  have f := h.third g u a c d
  have n : ¬bad G p w :=
    fun e => h.ne (e.room g u a.symm h.free h.l h.arm.left h.r h.right)
  rw [free_load f,ite_eq_right_iff.mpr (fun k => (n k).elim),free_load h.free]
  by_cases k : twicePaid G p z
  · have q : bad G p x := ⟨y,z,v,k.choose,h,k.choose_spec⟩
    simp [q,load,k]
  simpa using (light k).trans (Nat.le_add_right 1 (if bad G p x then 1 else 0))

theorem arm_load (g : Geometry G) (u : Peak G p) (f : Free (req G p) x)
    (a : G.Adj x y) (b : G.Adj x z) (c : G.Adj x w)
    (ab : y ≠ z) (ac : y ≠ w) (bc : z ≠ w) (k : twicePaid G p y) :
    load G p y + load G p z + load G p w ≤ 3 + load G p x := by
  rw [show load G p y = 2 by simp [load,k]]
  obtain ⟨v,e⟩ := k
  by_cases j : busy G p z
  · have := arm_side g u ⟨f,a,b,ab,e,j⟩ c ac.symm bc.symm
    omega
  by_cases l : busy G p w
  · have := arm_side g u ⟨f,a,c,ac,e,l⟩ b ab.symm bc
    omega
  have pair : ¬(bad G p z ∧ bad G p w) := fun ⟨o,q⟩ =>
    bc (o.unique g u b.symm f a ⟨_,e⟩ q c.symm)
  rw [free_load (clear.mpr j),free_load (clear.mpr l)]
  split_ifs <;> first | omega | tauto

theorem intake (g : Geometry G) (u : Peak G p) (f : Free (req G p) x) :
    (∑ i, flow G p i x) ≤ 3 + load G p x := by
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree x).trans (g.cubic x))
  have A : G.Adj x a := by rw [← mem_neighborFinset,e]; simp
  have B : G.Adj x b := by rw [← mem_neighborFinset,e]; simp
  have C : G.Adj x c := by rw [← mem_neighborFinset,e]; simp
  simp only [flow,f,and_true,adj_comm (G := G) (v := x)]
  rw [total g A B C ab ac bc]
  by_cases i : twicePaid G p a
  · exact arm_load g u f A B C ab ac bc i
  by_cases j : twicePaid G p b
  · have := arm_load g u f B C A bc ab.symm ac.symm j
    omega
  by_cases k : twicePaid G p c
  · have := arm_load g u f C A B ac.symm bc.symm ab k
    omega
  have := light i
  have := light j
  have := light k
  omega

end
end FourColor.Augment.Local.Density
