import MettapediaFourColor.LocalPortBarrierJoined

/-!
# Enlarging the boundary along spokes

A new vertex with one neighbour already inside increases the exit
count by at most one. A second such neighbour saves two exits.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)


include g in
theorem insert_cost (off : x ∉ W) :
    cost K (insert x W) + 2 * (K.neighborFinset x ∩ W).card = cost K W + 3 := by
  let c (i : V) := if K.Adj x i then 1 else 0
  have one (i : V) : (K.neighborFinset i \ insert x W).card + c i =
      (K.neighborFinset i \ W).card := by
    have eq : K.neighborFinset i \ insert x W = (K.neighborFinset i \ W).erase x := by
      ext
      simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
      tauto
    rw [eq]
    by_cases h : K.Adj x i
    · have m : x ∈ K.neighborFinset i \ W :=
        Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr h.symm,off⟩
      simp only [c,h,↓reduceIte]
      exact Finset.card_erase_add_one m
    have no : x ∉ K.neighborFinset i \ W :=
      fun q => h ((mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp q).1).symm
    rw [Finset.erase_eq_of_notMem no]
    simp [c,h]
  have sum := Finset.sum_congr (rfl : W = W) (fun i _ => one i)
  have hits : ∑ i ∈ W, c i = (K.neighborFinset x ∩ W).card := by
    unfold c
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    congr 1
    ext
    simp [and_comm]
  have self : K.neighborFinset x \ insert x W = K.neighborFinset x \ W := by
    ext v
    by_cases e : v = x <;> simp [e]
  rw [Finset.sum_add_distrib,hits] at sum
  have size := Finset.card_sdiff_add_card_inter (K.neighborFinset x) W
  rw [degree g] at size
  rw [sum_exits,sum_exits,Finset.sum_insert off,self]
  omega

include g in
theorem grow (dis : Disjoint A W) (near : ∀ i ∈ A, ∃ j ∈ W, K.Adj i j) :
    cost K (A ∪ W) ≤ cost K W + A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i T no ih =>
    obtain ⟨j,hj,e⟩ := near i (Finset.mem_insert_self _ _)
    obtain ⟨off,d⟩ := Finset.disjoint_insert_left.mp dis
    have lo := ih d fun k h => near k (Finset.mem_insert_of_mem h)
    have cap := insert_cost g (x := i) (W := T ∪ W) (by simp [off,no])
    have pos := Finset.card_pos.mpr
      (show (K.neighborFinset i ∩ (T ∪ W)).Nonempty from
        ⟨j,Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr e,Finset.mem_union_right T hj⟩⟩)
    rw [Finset.insert_union,Finset.card_insert_of_notMem no]
    omega

include g in
theorem grow_edge (dis : Disjoint A W) (near : ∀ i ∈ A, ∃ j ∈ W, K.Adj i j)
    (a : x ∈ A) (b : y ∈ A) (e : K.Adj x y) :
    cost K (A ∪ W) + 2 ≤ cost K W + A.card := by
  let T := A.erase x
  have lo := grow g (dis.mono_left (Finset.erase_subset x A))
    fun k h => near k (Finset.mem_erase.mp h).2
  obtain ⟨j,hj,q⟩ := near x a
  have off := Finset.disjoint_left.mp dis a
  have yj : y ≠ j := fun r => Finset.disjoint_left.mp dis b (r.symm ▸ hj)
  have cap := insert_cost g (x := x) (W := T ∪ W) (by simp [off,T])
  have pair : ({y,j} : Finset V) ⊆ K.neighborFinset x ∩ (T ∪ W) := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_inter,
      mem_neighborFinset,Finset.mem_union]
    exact ⟨⟨e,.inl (Finset.mem_erase.mpr ⟨e.ne.symm,b⟩)⟩,q,.inr hj⟩
  have pos := Finset.card_le_card pair
  rw [Finset.card_pair yj] at pos
  have count : T.card + 1 = A.card := Finset.card_erase_add_one a
  rw [← Finset.insert_union,show insert x T = A from Finset.insert_erase a] at cap
  change cost K (T ∪ W) ≤ _ + T.card at lo
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
