import MettapediaFourColor.LocalSignPivotCost

/-!
# The complete and partial rows use exactly the same alphabet
-/
namespace FourColor.Augment.Local.Sign
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open GoertzelV24TwoDefectParity Port Port.Vertex.Tally.Triad
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (g : Geometry G) {A : Chart G} {f : Sym2 V → Trit} {i j k : V}

omit [DecidableEq V] in
include g in
theorem complete (A : Chart G) (t : TaitColorable G) :
    ∃ z, A.image z ∧ ∀ i, z i ≠ 0 := by
  classical
  obtain ⟨r,sum,nz⟩ :=
    (exists_taitEdgeColoring_iff_exists_nowhereZeroFlow_of_degree_eq_three
      (G := G) (fun i => (degree_instance_independent i _ _).trans (g.cubic i))).mp t
  let k := fun e => if h : e ∈ G.edgeSet then r ⟨e,h⟩ else 0
  have n {i j : V} (ij : G.Adj i j) : k s(i,j) ≠ 0 := by
    rw [show k s(i,j) = r ⟨s(i,j),ij⟩ by exact dite_eq_left ij]
    exact nz _
  have ext : (fun e : G.edgeSet => k e.val) = r := by
    funext e
    unfold k
    simp [e.property]
  have z (i : V) : amount G k i = 0 := by
    unfold amount
    rw [ext]
    exact sum _
  let f := fun e => tint (k e)
  refine ⟨_,⟨f,?_,rfl⟩,?_⟩
  · intro i j k l ij ik il jk jl kl
    exact (adjacent_tint _ _ _ (n ij) (n ik) (n il)
      ((amount_at g ij ik il jk jl kl).symm.trans (z i))).1
  intro i
  obtain ⟨l,la,lb,m⟩ := last_neighbor g (A.left i) (A.right i) (A.ne i)
  have il := (m l).mpr (.inr (.inl rfl))
  exact (adjacent_tint _ _ _ (n (A.left i)) (n (A.right i)) (n il)
    ((amount_at g (A.left i) (A.right i) il (A.ne i) la.symm lb.symm).symm.trans (z i))).2

def OddUpdate (A : Chart G) (x : V → Trit) :=
  ∃ y, A.image y ∧ Pivot x y ∧ Odd (changed x y).card

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem subtract {x y : V → Trit} (h : A.image x) (t : A.image y) :
    A.image (y - x) := by
  convert combine t h 1 (-1) using 1
  funext i
  simp [sub_eq_add_neg]

omit [DecidableEq V] in
include g in
/-- An odd update exists exactly when some complete assignment has
the same sign at the two ends of this edge. The starting row does not
enter the right side. -/
theorem odd_update_iff {x : V → Trit} (c : Coherent A) (h : A.image x)
    (e : G.Adj i j) (tips : only x i j) :
    OddUpdate A x ↔ ∃ z, A.image z ∧ (∀ v, z v ≠ 0) ∧ z i = z j := by
  have xi := (tips i).mpr (.inl rfl)
  have xj := (tips j).mpr (.inr rfl)
  constructor
  · rintro ⟨y,k,p,w⟩
    refine ⟨x+y,add h k,(finish_by_parity g c h k e tips p w).1,?_⟩
    simpa [xi,xj] using ((odd_iff g c h k e tips p).mp w).1
  rintro ⟨z,t,full,same⟩
  have p : Pivot x (z-x) := by
    have q : ∀ a b : Trit, b ≠ 0 → a ≠ 0 → b-a = 0 ∨ b-a = a := by decide +kernel
    exact fun v => q _ _ (full v)
  refine ⟨z-x,subtract h t,p,(odd_iff g c h (subtract h t) e tips p).mpr ?_⟩
  simp [xi,xj,same,full]

end
end FourColor.Augment.Local.Sign
