import MettapediaFourColor.LocalPortBarrierTutte

/-!
# An odd patch seen through a single vertex

Keep x as the representative of the patch consisting of A and x.
Whenever the representative survives a Tutte deletion, the other
components can send edges only to the deleted vertices. Each requires
at least three exits and each deleted vertex can pay for only three.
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


def shrink (K : SimpleGraph V) (A : Finset V) (x : V) :
    SimpleGraph {v : V // v ∉ A} where
  Adj i j := K.Adj i.val j.val ∨
    (i.val = x ∧ j.val ≠ x ∧ ∃ t ∈ A, K.Adj j.val t) ∨
    (j.val = x ∧ i.val ≠ x ∧ ∃ t ∈ A, K.Adj i.val t)
  symm := by
    constructor
    rintro i j (e|e|e)
    · exact .inl e.symm
    · exact .inr (.inr e)
    exact .inr (.inl e)
  loopless := by
    constructor
    rintro i (e|e|e)
    · exact e.ne rfl
    · exact e.2.1 e.1
    exact e.2.1 e.1

variable {I : Type} [Fintype I] {f : I → Finset V}

include g in
theorem pay_components (internal : CubicDualInternallySixConnected K)
    (large : 6 ≤ A.card)
    (all : Finset.univ.biUnion f = (A ∪ S)ᶜ)
    (ne : ∀ i, (f i).Nonempty) (sep : ∀ i j, i ≠ j → Apart K (f i) (f j))
    (h : I) (avoid : ∀ i, i ≠ h → Apart K (f i) A) :
    Fintype.card I ≤ S.card + 1 := by
  classical
  let L := Finset.univ.erase h
  let B := L.biUnion f
  have off (i : I) (a : V) (p : a ∈ f i) : a ∉ A ∪ S := by
    apply Finset.mem_compl.mp
    rw [← all]
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,p⟩
  have low : 3 * L.card ≤ cost K B := by
    unfold B
    rw [union_cost (fun i _ j _ ij => sep i j ij)]
    rw [mul_comm,← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i _
    apply three g internal (ne i)
    apply large.trans
    exact Finset.card_le_card (fun v e => Finset.mem_compl.mpr
      (fun p => off i _ p (Finset.mem_union_left _ e)))
  have cap : cost K B ≤ cost K S := by
    rw [← flip K B]
    apply Finset.card_le_card
    intro d e
    obtain ⟨a,b⟩ := mem_exits.mp e
    rw [Finset.mem_compl] at a
    rw [Finset.notMem_compl] at b
    obtain ⟨i,l,p⟩ := Finset.mem_biUnion.mp b
    have ih := (Finset.mem_erase.mp l).1
    refine mem_exits.mpr ⟨?_,fun t => off i _ p (Finset.mem_union_right _ t)⟩
    by_contra t
    have out : d.fst ∉ A := fun u => (avoid i ih).2 p u d.adj.symm
    have al : d.fst ∈ Finset.univ.biUnion f := by
      rw [all,Finset.mem_compl,Finset.mem_union]
      exact not_or.mpr ⟨out,t⟩
    obtain ⟨j,_,q⟩ := Finset.mem_biUnion.mp al
    have ij : i = j := by
      by_contra e
      exact (sep i j e).2 p q d.adj.symm
    exact a (Finset.mem_biUnion.mpr ⟨i,l,ij.symm ▸ q⟩)
  have size : L.card = Fintype.card I - 1 := by
    rw [show L = Finset.univ.erase h from rfl,Finset.card_erase_of_mem
      (Finset.mem_univ _),Finset.card_univ]
  have := upper g S
  omega

include g in
theorem must_delete (internal : CubicDualInternallySixConnected K)
    (large : 6 ≤ A.card) (out : x ∉ A)
    (many : S.card + 2 ≤ Fintype.card I)
    (all : Finset.univ.biUnion f = (A ∪ S)ᶜ)
    (ne : ∀ i, (f i).Nonempty)
    (sep : ∀ i j, i ≠ j → Apart K (f i) (f j) ∧
      ∀ a b : {v : V // v ∉ A}, a.val ∈ f i → b.val ∈ f j →
        ¬ (shrink K A x).Adj a b) : x ∈ S := by
  by_contra xs
  have mem : x ∈ Finset.univ.biUnion f := by
    rw [all,Finset.mem_compl,Finset.mem_union]
    exact not_or.mpr ⟨out,xs⟩
  obtain ⟨h,_,hx⟩ := Finset.mem_biUnion.mp mem
  apply (show ¬ Fintype.card I ≤ S.card + 1 from by omega)
  apply pay_components g internal large all ne (fun i j e => (sep i j e).1) h
  intro i ih
  have distinct {a : V} (ha : a ∈ f i) : a ∉ A := by
    have u : a ∈ Finset.univ.biUnion f := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩
    rw [all,Finset.mem_compl,Finset.mem_union] at u
    exact (not_or.mp u).1
  refine ⟨Finset.disjoint_left.mpr (fun _ p => distinct p),?_⟩
  intro a b ha hb e
  have ax : a ≠ x := fun q => Finset.disjoint_left.mp (sep i h ih).1.1 ha (q.symm ▸ hx)
  exact (sep i h ih).2 ⟨a,distinct ha⟩ ⟨x,out⟩ ha hx (.inr (.inr ⟨rfl,ax,b,hb,e⟩))

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
