import MettapediaFourColor.LocalPortBarrierGrow

/-!
# Six distinct exterior neighbours

The lower bound of six exits forces every available port to leave
the ring. Two exits cannot meet the same exterior vertex, since
adjoining that vertex would leave a large region with only five exits.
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


structure Spokes (K : SimpleGraph V) (W : Finset V) (p u : Fin 6 ↪ V) : Prop where
  inside : ∀ i, p i ∈ W
  away : ∀ i, u i ∉ W
  edge : ∀ i, K.Adj (p i) (u i)
  all : ∀ x ∈ W, ∀ y ∉ W, K.Adj x y → ∃ i, p i = x ∧ u i = y

variable {p u : Fin 6 ↪ V}

include g in
theorem distinct_exit (internal : CubicDualInternallySixConnected K)
    (big : 6 ≤ W.card) (room : 7 ≤ Wᶜ.card) (width : cost K W ≤ 6)
    (out : x ∉ W) (a : y ∈ W) (b : z ∈ W) (l : K.Adj y x) (r : K.Adj z x) :
    y = z := by
  by_contra e
  have pair : ({y,z} : Finset V) ⊆ K.neighborFinset x ∩ W := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,
      Finset.mem_inter,mem_neighborFinset]
    exact ⟨⟨l.symm,a⟩,r.symm,b⟩
  have len := Finset.card_le_card pair
  rw [Finset.card_pair e] at len
  have step := insert_cost g out
  have size := Finset.card_insert_of_notMem out
  have next : 6 ≤ (insert x W)ᶜ.card := by
    rw [Finset.card_compl] at room ⊢
    omega
  have := large g internal (by omega) next
  omega

include g in
theorem port_supply (internal : CubicDualInternallySixConnected K)
    (big : 6 ≤ W.card) (room : 7 ≤ Wᶜ.card) (ring : Ringed K W)
    (sub : rimSet p ⊆ W) (shield : Apart K (W \ rimSet p) Wᶜ) :
    ∃ u, Spokes K W p u := by
  have low := large g internal big (by omega)
  have high := ring.bound g Finset.sdiff_subset shield
  rw [Finset.card_sdiff_of_subset sub,rim_card] at high
  have mem := fun i => sub (on_rim p i)
  have hit (i : Fin 6) : ∃ t, t ∉ W ∧ K.Adj (p i) t := by
    by_contra! h
    let A := insert (p i) (W \ rimSet p)
    have incl : A ⊆ W := Finset.insert_subset (mem i) Finset.sdiff_subset
    have prot : Apart K A Wᶜ := by
      refine ⟨Finset.disjoint_left.mpr (fun _ m n => Finset.mem_compl.mp n (incl m)),?_⟩
      intro x y a b e
      rcases Finset.mem_insert.mp a with rfl|a
      · exact h y (Finset.mem_compl.mp b) e
      exact shield.2 a b e
    have c := ring.bound g incl prot
    have no : p i ∉ W \ rimSet p := fun e => (Finset.mem_sdiff.mp e).2 (on_rim p i)
    unfold A at c
    rw [Finset.card_insert_of_notMem no,Finset.card_sdiff_of_subset sub,rim_card] at c
    omega
  choose v off adj using hit
  have inj : Function.Injective v := by
    intro i j e
    exact p.injective (distinct_exit g internal big room (by omega) (off i) (mem i)
      (mem j) (adj i) (e.symm ▸ adj j))
  refine ⟨⟨v,inj⟩,mem,off,adj,?_⟩
  intro x a y b e
  have inP : x ∈ rimSet p := by
    by_contra h
    exact shield.2 (Finset.mem_sdiff.mpr ⟨a,h⟩) (Finset.mem_compl.mpr b) e
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inP
  obtain ⟨j,hj,k,hk,l,r,d⟩ := ring _ a
  refine ⟨i,rfl,?_⟩
  rcases list_three g l r (adj i) d (fun h => off i (h ▸ hj)) (fun h => off i (h ▸ hk))
      y e with rfl|rfl|rfl
  · exact (b hj).elim
  · exact (b hk).elim
  rfl

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
