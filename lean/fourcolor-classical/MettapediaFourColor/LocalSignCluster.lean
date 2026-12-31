import MettapediaFourColor.LocalSignPhase

/-!
# Parity and connected components of a zero set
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

variable {x : V → Trit}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem dye_inj : Function.Injective dye := by
  change ∀ ⦃i j⦄, dye i = dye j → i = j
  decide +kernel

omit [DecidableEq V] in
include g in
theorem same_label (h : Balanced G f) (zi : A.row f i = 0)
    (zj : A.row f j = 0) (e : G.Adj i j) :
    f s(i,A.a i) = f s(j,A.a j) := by
  rw [← flat g h zi e,Sym2.eq_swap,flat g h zj e.symm]

omit [DecidableEq V] in
include g in
theorem three_separate (h : A.image x) (ij : G.Adj i j) (ik : i ≠ k) (jk : j ≠ k)
    (tips : ∀ v, x v = 0 ↔ v = i ∨ v = j ∨ v = k) : False := by
  classical
  obtain ⟨f,s,rfl⟩ := h
  have b : ∑ v ∈ ({i,j,k} : Finset V), amount G (stain f) v = 0 := by
    refine sum_vertexKirchhoffSum_on_boundary_eq_zero (G := G) (fun e => stain f e.val) _ ?_
    intro v hv
    have d : ¬(v = i ∨ v = j ∨ v = k) := by simpa using hv
    change amount G (stain f) v = 0
    rw [reading g A s,ite_eq_right (mt (tips v).mp d)]
  have zi := (tips i).mpr (.inl rfl)
  have zj := (tips j).mpr (.inr (.inl rfl))
  have zk := (tips k).mpr (.inr (.inr rfl))
  rw [sum_insert (by simp [ij.ne,ik]),Finset.sum_pair jk,
    reading g A s,reading g A s,reading g A s,ite_eq_left zi,ite_eq_left zj,
    ite_eq_left zk,same_label g s zi zj ij,← add_assoc,ink_twice,zero_add] at b
  exact bright _ b

omit [DecidableEq V] in
include g in
/-- Each component with a constant repeated label is closed under
having two neighbours in that component. -/
theorem closure (h : Balanced G f)
    (zi : A.row f i = 0) (zj : A.row f j = 0) (n : i ≠ j)
    (ki : G.Adj k i) (kj : G.Adj k j)
    (same : f s(i, A.a i) = f s(j, A.a j)) :
    A.row f k = 0 ∧ f s(k,A.a k) = f s(i,A.a i) := by
  classical
  have shared : f s(k,i) = f s(k,j) := by
    rw [Sym2.eq_swap (a := k),Sym2.eq_swap (a := k),
      flat g h zi ki.symm,flat g h zj kj.symm,same]
  have atK := reading g A h k
  obtain ⟨l,li,lj,m⟩ := last_neighbor g ki kj n
  have kl := (m l).mpr (.inr (.inl rfl))
  have z : A.row f k = 0 := by
    by_contra away
    have r : stain f s(k,i) = stain f s(k,j) := congrArg dye shared
    rw [ite_eq_right away,amount_at g kl ki kj li lj n,r,ink_twice,add_zero] at atK
    exact bright _ atK
  exact ⟨z,same_label g h z zi ki⟩

end
end FourColor.Augment.Local.Sign
