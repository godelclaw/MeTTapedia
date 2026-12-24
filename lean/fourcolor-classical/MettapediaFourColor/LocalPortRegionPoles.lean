import MettapediaFourColor.LocalPortRegionCorner

/-!
# Where the odd regions are

For any two perfect matchings meeting on a single edge, only the
faces opposite that edge in the two incident triangles contribute
to the sum of region labels on odd faces.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}

def Tested (D : Data K) (M : SimpleGraph V) :=
  ∀ p : Face D → Ink, Flat D M p → (∑ f ∈ oddFaces D, p f) = 0

include sphere g in
theorem cancel (m : Local.Full K M) (h : Local.Full K H)
    (s : Flat D M p) {U : Finset V}
    (inside : ∀ ⦃i j⦄, i ∈ U → H.Adj i j → j ∈ U)
    (free : ∀ ⦃i j⦄, i ∈ U → H.Adj i j → ¬M.Adj i j) :
    (∑ i ∈ U, loadAt D M p i) = 0 := by
  choose t edge using h.hit
  apply Finset.sum_involution (fun i _ => t i)
  · intro i u
    exact (ink_zero _ _).mpr (carry sphere g m s ⟨h.sub (edge i),free u (edge i)⟩)
  · intro i _ _; exact (edge i).ne.symm
  · intro i u; exact inside u (edge i)
  intro i _
  exact h.unique (edge _) (edge i).symm

include sphere g in
theorem poles (t : Partner K M H x y) (s : Flat D M p) :
    (∑ f ∈ oddFaces D, p f) =
      p (corner D x y t.edge) + p (corner D y x t.edge.symm) := by
  let U := (Finset.univ.erase x).erase y
  have off : ∀ ⦃i j⦄, i ∈ U → H.Adj i j → ¬M.Adj i j := by
    intro i j u a b
    have d := (Finset.mem_erase.mp u)
    exact (Sym2.eq_iff.mp ((t.shared _ _).mp ⟨b,a⟩)).elim
      (fun z => (Finset.mem_erase.mp d.2).1 z.1) (fun z => d.1 z.1)
  have closed : ∀ ⦃i j⦄, i ∈ U → H.Adj i j → j ∈ U := by
    intro i j u e
    have q := Finset.mem_erase.mp u
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩⟩
    · rintro rfl
      exact (Finset.mem_erase.mp q.2).1 (t.second.unique e.symm t.mark.2.symm)
    rintro rfl
    exact q.1 (t.second.unique e.symm t.mark.2)
  have zero := cancel sphere g t.first t.second s closed off
  unfold U at zero
  rw [← total s,← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨t.edge.ne.symm,Finset.mem_univ y⟩),
    zero,add_zero,corner_sum sphere g t.first s t.mark.1,
    corner_sum sphere g t.first s t.mark.1.symm,s.same t.edge t.mark.1,
    add_add_add_comm,ink_twice,zero_add]

include sphere g in
theorem test_iff (m : Local.Full K M) :
    Tested D M ↔ Ready K M := by
  constructor
  · intro t
    apply (even_complement g m (a := (1,0)) (b := (0,1))
      (by decide) (by decide) (by decide)).mpr
    intro x
    obtain ⟨q,h⟩ := FaceCut.integrate D sphere g (Cap.wall_circuit g m x).closed
    have s : Flat D M q := by
      intro d e
      rw [← ink_zero,h d,Cap.wall_val d.adj]
      rw [inkOff,ite_eq_left (show s(d.fst,d.snd) ∈ M.edgeSet from e),ite_self]
    refine Eq.trans ?_ ((total s).trans (t q s))
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨j,r⟩ := m.hit i
    obtain ⟨k,_,ik,_,jk,_,_⟩ := arms g (m.sub r)
    have w : ¬ M.Adj i k := fun z => jk (m.unique r z)
    have eq : Cap.side D q i k + Cap.side D q k i = Cap.wall K M x s(i,k) := by
      rw [Cap.side_val D q ik,Cap.side_val D q ik.symm]
      exact h ⟨(i,k),ik⟩
    rw [jump sphere g m s (show (K \ M).Adj i k from ⟨ik,w⟩),eq,Cap.wall_val ik]
    simp [inkOff,w]
  rintro ⟨_,H,h,off⟩ p s
  rw [← total s]
  exact cancel sphere g m h s (fun _ _ _ _ => Finset.mem_univ _)
    (fun _ _ _ e z => off _ _ z e)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
