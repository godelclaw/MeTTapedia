import MettapediaFourColor.LocalPortBridgeLoss

/-!
# An exact test on the lost matching endpoints

There is no need to preserve the initial matching. Its edges that stay
pair off vertices in each new circuit. Its lost edges each contribute
one mark at either end. The only test is whether those marks cancel
modulo two on each new circuit, even when many changes interact.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation Barrier
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} {K A B C L F H : SimpleGraph V} {w : Fin 6 ↪ V}
  {S T : V → Prop} {x y i j k : V}

variable [Fintype V]

def token (F L : SimpleGraph V) (i : V) := ∃ j, (F \ L).Adj i j

def charge (F L : SimpleGraph V) (i : V) : F2 :=
  Local.weight (fun j => L.Reachable i j ∧ token F L j)

theorem count (m : Local.Full K F) (L : SimpleGraph V) (i : V) :
    EvenAt L i ↔ charge F L i = 0 := by
  let T := fun j => L.Reachable i j ∧ ¬ token F L j
  have paired : Local.weight T = 0 := by
    apply weight_pair m.toPairingChange
    rintro j ⟨r,h⟩
    obtain ⟨k,e⟩ := m.hit j
    have a : L.Adj j k := Classical.byContradiction fun n => h ⟨k,e,n⟩
    refine ⟨k,e,r.trans a.reachable,?_⟩
    rintro ⟨l,f,n⟩
    exact n ((m.unique e.symm f) ▸ a.symm)
  rw [weight_even]
  have eq : (∑ _ ∈ Finset.univ.filter (L.Reachable i), (1 : F2)) =
      Local.weight T + charge F L i := by
    simp only [charge,Local.weight,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases b : token F L j <;> simp [T,b]
  rw [eq,paired,zero_add]

theorem support (m : Local.Full K F) (s : ∀ i, token F L i → S i) :
    (∀ i, EvenAt L i) ↔ ∀ i, S i → charge F L i = 0 := by
  refine ⟨fun h i _ => (count m L i).mp (h i),fun h i => ?_⟩
  by_contra odd
  obtain ⟨j,k,r,_,e⟩ := crosses m odd
  have p := (count m L j).mpr (h j (s _ ⟨k,e⟩))
  have eq : L.Reachable i = L.Reachable j :=
    funext fun _ => propext ⟨fun u => r.symm.trans u,fun u => r.trans u⟩
  unfold EvenAt at *
  apply odd
  convert p using 2
  ext v
  simp only [Finset.mem_filter,eq]

variable [DecidableRel K.Adj] (g : Geometry K)

include g in
theorem test (o : Opening K C w) (m : Local.Full K F)
    (s : ∀ i, token F (join C w) i → S i) :
    Ready K (K \ join C w) ↔ ∀ i, S i → charge F (join C w) i = 0 := by
  rw [← support m s,ready_iff g o.sub o.two (w 0)]
  exact ⟨fun h => last_component m h,fun h i _ => h i⟩

include g in
theorem along (o : Opening K C w) (m : Local.Full K F)
    (s : (F \ join C w) ≤ A \ C) (one : OneCircuit A C (w 2) (w 3)) :
    Ready K (K \ join C w) ↔
      ∀ i, (diff A C).Reachable (w 2) i → charge F (join C w) i = 0 := by
  apply test g o m
  rintro i ⟨j,e⟩
  exact (one.2 (i := i) (j := j) (.inl (s e))).1

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
