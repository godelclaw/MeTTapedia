import MettapediaFourColor.LocalPortBank

/-!
# Closing exterior paths along the rim

In a field with one nonzero vertex sum there has to be a second
such vertex in the same component of nonzero edges. For a field of
differences with the rim removed both vertices lie on the rim. Close
the path there. Integrating this closed field on the sphere separates
the two arcs, without cutting any link of the disk on which the old
difference vanished.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

variable {x y : V}

def support (G : SimpleGraph V) (f : Sym2 V → Ink) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ f s(i,j) ≠ 0
  symm := by
    constructor
    intro i j e
    exact ⟨e.1.symm,by rw [Sym2.eq_swap]; exact e.2⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem second_source (g : Geometry G) (z : amount G f x ≠ 0) :
    ∃ y, y ≠ x ∧ amount G f y ≠ 0 ∧ (support G f).Reachable x y := by
  let R (i) := (support G f).Reachable x i
  let k := Sym2.lift ⟨fun i j => if R i ∧ R j then f s(i,j) else 0,
    fun i j => by
      dsimp only
      rw [Sym2.eq_swap]
      by_cases h : R i <;> simp [h]⟩
  have eq (i j) (e : G.Adj i j) : k s(i,j) = if R i then f s(i,j) else 0 := by
    change (if R i ∧ R j then f s(i,j) else 0) = _
    by_cases h : R i
    · by_cases d : f s(i,j) = 0
      · simp [d]
      have r : R j := h.trans (Adj.reachable (show (support G f).Adj i j from ⟨e,d⟩))
      simp [h,r]
    simp [h]
  have atV (i) : amount G k i = if R i then amount G f i else 0 := by
    obtain ⟨j,l,m,jl,jm,lm,t⟩ := Finset.card_eq_three.mp
      ((G.card_neighborFinset_eq_degree i).trans
        ((degree_instance_independent i _ _).trans (g.cubic i)))
    have mem (w) : G.Adj i w ↔ w ∈ ({j,l,m} : Finset V) := by rw [← mem_neighborFinset,t]
    have a := (mem j).mpr (by simp)
    have b := (mem l).mpr (by simp)
    have c := (mem m).mpr (by simp)
    rw [amount_at g a b c jl jm lm,amount_at g a b c jl jm lm,eq i _ a,eq i _ b,eq i _ c]
    split <;> simp
  by_contra! h
  have one : ∑ i ∈ ({x} : Finset V), amount G k i = 0 := by
    apply sum_vertexKirchhoffSum_on_boundary_eq_zero (G := G) (fun e => k e.val)
    intro i n
    change amount G k i = 0
    rw [atV]
    exact ite_eq_right_iff.mpr (fun u => Classical.byContradiction fun t =>
      h i (by simpa using n) t u)
  rw [Finset.sum_singleton,atV,ite_eq_left (show R x from .refl _)] at one
  exact z one

def outline (D : Data G) (u : Face D) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ Border D u s(i,j)
  symm := by
    constructor
    intro i j e
    exact ⟨e.1.symm,by rw [Sym2.eq_swap]; exact e.2⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem around_rim (s : left D m = u) (t : left D n = u) :
    (outline D u).Reachable m.snd n.snd := by
  let R := D.toRotationSystem
  have mem : n ∈ R.faceOrbit m := by
    rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    exact (on_rim _).mpr (t.trans s.symm)
  obtain ⟨i,rfl⟩ := (R.mem_faceOrbit.mp mem).exists_nat_pow_eq
  suffices ∀ j : ℕ, (outline D u).Reachable m.snd ((R.phi ^ j) m).snd ∧
      left D ((R.phi ^ j) m) = u from (this i).1
  intro j
  induction j with
  | zero => exact ⟨.refl _,s⟩
  | succ j ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    let d := (R.phi ^ j) m
    have e := (advance_left d).trans ih.2
    have k : (outline D u).Adj (advance D d).fst (advance D d).snd :=
      ⟨(advance D d).adj,advance D d,rfl,e⟩
    rw [(ends d).1] at k
    exact ⟨ih.1.trans k.reachable,e⟩


include sphere in
theorem close (g : Geometry G) (s : left D m = u)
    (jump : p (outer D m) ≠ p (outer D (advance D m))) (a : Ink) :
    ∃ n : G.Dart, left D n = u ∧ ∃ q : Face D → Ink, n.snd ≠ m.snd ∧
      (∀ ⦃i j⦄, (disk D u).Adj i j → p i = p j → q i = q j) ∧
      ∀ d : G.Dart, left D d = u → q (outer D d) + q (outer D (advance D d)) =
        pin m.snd a d.snd + pin n.snd a d.snd := by
  let k := strip D u p
  have z : amount G k m.snd ≠ 0 := by
    unfold k
    rw [rim_amount sphere g s p,ne_eq,ink_zero]
    exact jump
  obtain ⟨y,d,b,t⟩ := second_source g z
  obtain ⟨j,l,rfl⟩ := amount_site sphere g b
  obtain ⟨f,w⟩ := thread_of_reachable g (H := support G k) (fun _ _ h => h.1) a t
  obtain ⟨h,v⟩ := thread_of_reachable g (H := outline D u)
    (fun _ _ e => e.1) a (around_rim s l)
  have both := w.ends.add v.ends
  rw [show ∀ x : V → Ink, x + x = 0 from fun x => funext fun _ => ink_twice _] at both
  obtain ⟨q,e⟩ := FaceCut.integrate D sphere g both
  have quiet (i : G.Dart) (r : ¬Border D u i.edge) :
      q (left D i) + q (outer D i) = f i.edge := by
    have zero := (v.support i.fst i.snd).resolve_right (fun t => r t.2.1.2)
    exact (e i).trans (by rw [Pi.add_apply,zero,add_zero]; rfl)
  have field_eq (x y) (adj : G.Adj x y) : f s(x,y) = strip D u q s(x,y) := by
    let i : G.Dart := ⟨(x,y),adj⟩
    by_cases r : Border D u s(x,y)
    · have off : k s(x,y) = 0 := ite_eq_left r
      exact ((w.support x y).resolve_right (fun t => t.2.1.2 off)).trans (ite_eq_left r).symm
    exact (quiet i r).symm.trans (strip_off i r).symm
  refine ⟨j,l,q,d,?_,?_⟩
  · rintro _ _ ⟨c,b,_,i,rfl,rfl⟩ eq
    have away : ¬Border D u i.edge := (not_congr (border_iff i)).mpr (not_or.mpr ⟨c,b⟩)
    have zero : k i.edge = 0 := (strip_off i away).trans ((ink_zero _ _).mpr eq)
    rw [← ink_zero]
    exact (quiet i away).trans ((w.support _ _).resolve_right (fun z => z.2.1.2 zero))
  intro i hi
  rw [← rim_amount sphere g hi q]
  have r := around_rho D sphere g
  have c := i.adj.symm
  have l := r.three g c
  rw [amount_at g c (r.near c) (r.near (r.near c)) (r.away c).symm l.1.symm l.2.1.symm,
    ← field_eq _ _ c,← field_eq _ _ (r.near c),← field_eq _ _ (r.near (r.near c))]
  exact w.ends _ _ _ _ c (r.near c) (r.near (r.near c)) (r.away c).symm l.1.symm l.2.1.symm


end
end FourColor.Augment.Local.Port.Dual
