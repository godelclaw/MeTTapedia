import MettapediaFourColor.LocalPortBarrierSupply

/-!
# Whole components of a change between two circuit covers

Compare two fields of edges. On the common edges nothing changes.
On each whole component of the disagreement graph choose either field.
The choice at a vertex determines every incident edge, including those
shared with the other field.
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

abbrev diff (A B : SimpleGraph V) := (A \ B) ⊔ (B \ A)

def Closed (A B : SimpleGraph V) (S : V → Prop) :=
  ∀ ⦃i j⦄, (diff A B).Adj i j → S i → S j

theorem component (A B : SimpleGraph V) (i : V) :
    Closed A B ((diff A B).Reachable i) :=
  fun _ _ e v => v.trans e.reachable

theorem Closed.incidence (h : Closed A B S) :
    (Cut.sew S B A).Adj i j ↔ if S i then B.Adj i j else A.Adj i j := by
  by_cases a : S i
  · simp [Cut.sew,a]
  by_cases b : S j
  · have eq : B.Adj i j ↔ A.Adj i j := by
      exact ⟨fun p => Classical.byContradiction fun q =>
        a (h (i := j) (j := i) (.inr ⟨p.symm,fun e => q e.symm⟩) b),
        fun p => Classical.byContradiction fun q =>
        a (h (i := j) (j := i) (.inl ⟨p.symm,fun e => q e.symm⟩) b)⟩
    simp [Cut.sew,a,b,eq]
  simp [Cut.sew,a,b]

theorem Closed.change (h : Closed A B S) :
    (diff A (Cut.sew S B A)).Adj i j ↔ S i ∧ (diff A B).Adj i j := by
  simp only [diff,sup_adj,sdiff_adj,h.incidence]
  split <;> tauto

theorem combine (S T : V → Prop) (A B : SimpleGraph V) :
    Cut.sew T B (Cut.sew S B A) = Cut.sew (fun i => S i ∨ T i) B A := by
  ext i j
  simp only [Cut.sew]
  tauto

theorem commute (S T : V → Prop) (A B : SimpleGraph V) :
    Cut.sew T B (Cut.sew S B A) = Cut.sew S B (Cut.sew T B A) := by
  rw [combine,combine]
  exact congrArg (fun p => Cut.sew p B A) (funext fun _ => propext or_comm)

variable [Fintype V]

structure Cover (K A : SimpleGraph V) (w : Fin 6 ↪ V) : Prop where
  inside : A ≤ K
  deg : ∀ i, A.degree i = if i = w 0 ∨ i = w 5 then 0 else 2
  ab : A.Adj (w 1) (w 2)
  cd : A.Adj (w 3) (w 4)

theorem covered (a : Opening K A w) : Cover K A w :=
  ⟨a.inside,a.deg,a.ab,a.cd⟩

theorem Cover.mix (a : Cover K A w) (b : Cover K B w)
    (h : Closed A B S) : Cover K (Cut.sew S B A) w := by
  refine ⟨fun _ _ e => e.elim (fun t => b.inside t.2) (fun t => a.inside t.2),?_,?_,?_⟩
  · intro l
    by_cases v : S l
    · have eq : (Cut.sew S B A).neighborFinset l = B.neighborFinset l := by
        ext t
        simp only [mem_neighborFinset,h.incidence,v,↓reduceIte]
      rw [← card_neighborFinset_eq_degree,eq,card_neighborFinset_eq_degree,b.deg]
    have eq : (Cut.sew S B A).neighborFinset l = A.neighborFinset l := by
      ext t
      simp only [mem_neighborFinset,h.incidence,v,↓reduceIte]
    rw [← card_neighborFinset_eq_degree,eq,card_neighborFinset_eq_degree,a.deg]
  · rw [h.incidence]
    split
    · exact b.ab
    exact a.ab
  rw [h.incidence]
  split
  · exact b.cd
  exact a.cd

theorem Cover.force (a : Cover K A w) (b : Opening K B w) :
    Opening K (Cut.sew ((diff A B).Reachable (w 2)) B A) w := by
  have t := component A B (w 2)
  have c := a.mix (covered b) t
  refine ⟨c.inside,c.deg,c.ab,c.cd,b.xa,b.bc,b.dy,b.yx,?_⟩
  rw [t.incidence,ite_eq_left (Reachable.refl _)]
  exact b.missing

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
