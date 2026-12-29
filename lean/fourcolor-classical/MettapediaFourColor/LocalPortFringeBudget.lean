import MettapediaFourColor.LocalPortFringeComponent

/-!
# A joint bound on the curvature of all holes
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

open FourColor.Augment.Local.Port.Height.Flood (Fives)

variable [Fintype W] [G.LocallyFinite] [DecidableEq W] (geo : WheelGeometricDomain.Data R)

omit [DecidableEq W] in
def tax (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) :=
  Finset.univ.filter fun x => G.degree x = 5 ∧ ¬(spokesIn G s x).Nonempty

omit [DecidableEq W] in
theorem tax_mono (sub : t ⊆ s) : tax G s ⊆ tax G t := by
  intro x mx
  obtain ⟨_,f,k⟩ := Finset.mem_filter.mp mx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,?_⟩
  rintro ⟨y,e⟩
  obtain ⟨m,l⟩ := mem_spokesIn.mp e
  exact k ⟨y,mem_spokesIn.mpr ⟨sub m,l⟩⟩

include geo
theorem expense (c : G.Preconnected) (big : 7 ≤ (sᶜ).card)
    (a : Sealed G s t) (n : t.Nonempty) :
    6 ≤ (edge G t).card + (t ∩ tax G s).card := by
  by_cases two : 2 ≤ t.card
  · by_cases cost : 6 ≤ (edge G t).card
    · omega
    have le : sᶜ \ edge G t ⊆ beyond G t := fun i m =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (fun k =>
        Finset.mem_compl.mp (Finset.mem_sdiff.mp m).1 (a.1 k)),(Finset.mem_sdiff.mp m).2⟩
    have many := Finset.le_card_sdiff (s := edge G t) (t := sᶜ)
    have h := Finset.card_le_card le
    exact (cost (length geo c two (by omega))).elim
  have one := Finset.card_pos.mpr n
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
  have size : edge G {x} = G.neighborFinset x := by
    ext y
    simp only [mem, Finset.Nonempty, mem_spokesIn, Finset.mem_singleton,
      mem_neighborFinset]
    exact ⟨fun ⟨_,i,a,e⟩ => a ▸ e.symm,fun h => ⟨h.ne.symm,x,rfl,h.symm⟩⟩
  rw [size,card_neighborFinset_eq_degree]
  have low := geo.minimum_degree x
  by_cases k : G.degree x = 5
  · have m : x ∈ tax G s := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,?_⟩
      rintro ⟨y,e⟩
      obtain ⟨i,l⟩ := mem_spokesIn.mp e
      exact l.ne (Finset.mem_singleton.mp (a.2 (Finset.mem_singleton_self _) i l)).symm
    rw [Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr m),Finset.card_singleton]
    omega
  omega

theorem debt (c : G.Preconnected) (big : 7 ≤ (sᶜ).card)
    (large : ∀ i ∈ sᶜ, (spokesIn G sᶜ i).Nonempty) :
    total G s ≤ ((s ∩ tax G s).card : ℤ) + ∑ x ∈ sᶜ, ((starts R s x).card : ℤ) := by
  let f := fun y => weight G s y - (if y ∈ tax G s then (1 : ℤ) else 0) -
    ∑ x ∈ sᶜ, if y ∈ starts R s x then (1 : ℤ) else 0
  have add (t : Finset W) : ∑ i ∈ t, f i = (∑ i ∈ t, weight G s i) -
      ((t ∩ tax G s).card : ℤ) - ∑ x ∈ sᶜ, ((t ∩ starts R s x).card : ℤ) := by
    simp only [f,Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := t) (t := sᶜ)]
    simp
  have z : ∑ i ∈ s, f i ≤ 0 := by
    apply component_sum (G := G)
    intro t a n k
    have ne : t ≠ Finset.univ := by
      intro e
      have eq := Finset.eq_univ_of_forall (fun i => a.1 (e.symm ▸ Finset.mem_univ i))
      simp [eq] at big
    have six := k.six geo c n ne
    have due := expense geo c big a n
    have sd := a.support geo large
    rw [Finset.sum_comm] at sd
    simp only [Finset.sum_ite_mem,Finset.sum_const,Int.nsmul_eq_mul,mul_one] at sd
    have eq : ∑ i ∈ t, weight G s i = total G t :=
      Finset.sum_congr rfl fun _ m => a.agree geo m
    rw [add,eq]
    omega
  have eq (x) : s ∩ starts R s x = starts R s x :=
    Finset.inter_eq_right.mpr fun _ m => (mem_starts.mp m).1
  rw [add] at z
  simp_rw [eq] at z
  unfold total
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
