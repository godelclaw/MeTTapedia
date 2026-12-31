import MettapediaFourColor.ShoreQuery
import MettapediaFourColor.LocalPortMomentDisk

/-!
# Passing between separated sets in one cyclic link
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.RingCut
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {H : SimpleGraph W} {R : Data H}
  {A B : Set W} {x y u v : W} {k : ℕ} [NeZero k] {z : Fin k → W}

theorem unique_end (a : Corner R x y u) (b : Corner R x y v) : u = v := by
  obtain ⟨_,_,p⟩ := a
  obtain ⟨_,_,q⟩ := b
  exact congrArg (fun e : H.Dart => e.snd) (p.symm.trans q)

theorem unique_start (a : Corner R x u y) (b : Corner R x v y) : u = v := by
  obtain ⟨_,_,p⟩ := a
  obtain ⟨_,_,q⟩ := b
  exact congrArg (fun e : H.Dart => e.snd) (R.vertexRotation.injective (p.trans q.symm))

theorem next_corner (e : H.Adj x u) : ∃ v, Corner R x u v := by
  let d : H.Dart := ⟨(x,u),e⟩
  let b := R.vertexRotation d
  have eq : b.fst = x := R.vertexRotation_fst d
  have adj : H.Adj x b.snd := eq ▸ b.adj
  exact ⟨b.snd,e,adj,Dart.ext b _ (Prod.ext eq rfl)⟩

theorem across (c : Corner R x u v) [H.LocallyFinite] (tri : Triangular R) :
    H.Adj u v := by
  obtain ⟨a,_⟩ := Corner.rotate R tri c
  exact a

variable [H.LocallyFinite] [Finite W]

theorem spin (cyclic : R.IsVertexwiseCyclic) (t : W → Prop)
    (e : H.Adj x u) (f : H.Adj x v) (a : t u)
    (go : ∀ ⦃i j⦄, Corner R x i j → t i → t j) : t v := by
  let d : H.Dart := ⟨(x,u),e⟩
  obtain ⟨n,_,eq⟩ := FacialStarCompletion.covers R cyclic d ⟨(x,v),f⟩ rfl
  suffices ∀ i, t ((R.vertexRotation ^ i) d).snd from by
    have r := this n
    rw [eq] at r
    exact r
  intro i
  induction i with
  | zero => exact a
  | succ i ih =>
    let w := (R.vertexRotation ^ i) d
    have start : w.fst = x := FacialStarCompletion.pow_fst R d i
    have stop : (R.vertexRotation w).fst = x := (R.vertexRotation_fst w).trans start
    rw [pow_succ',Equiv.Perm.mul_apply]
    apply go _ ih
    have wa : H.Adj x w.snd := start ▸ w.adj
    have wb : H.Adj x (R.vertexRotation w).snd := stop ▸ (R.vertexRotation w).adj
    have g : w = ⟨(x,w.snd),wa⟩ := Dart.ext w _ (Prod.ext start rfl)
    exact ⟨wa,wb,(congrArg R.vertexRotation g).symm.trans
      (Dart.ext (R.vertexRotation w) _ (Prod.ext stop rfl))⟩

/-- The immediate predecessor lies on the first side, the immediate
successor on the second. -/
def Gate (R : Data H) (A B : Set W) (x y : W) :=
  (∃ i ∈ A, Corner R x i y) ∧ (∃ j ∈ B, Corner R x y j)

/-- Two separated sets in a cyclic link must have a gate in each
direction if the remaining neighbours are pairwise nonadjacent. -/
theorem gate (cyclic : R.IsVertexwiseCyclic) (tri : Triangular R)
    (cut : ∀ ⦃i j⦄, i ∈ A → j ∈ B → ¬ H.Adj i j)
    (apart : Disjoint A B)
    (a : u ∈ A) (b : v ∈ B) (e : H.Adj x u) (f : H.Adj x v)
    (gap : ∀ ⦃i j⦄, H.Adj x i → H.Adj x j → i ∉ A → i ∉ B →
      j ∉ A → j ∉ B → ¬ H.Adj i j) :
    ∃ y, y ∉ A ∧ y ∉ B ∧ Gate R A B x y := by
  by_contra no
  let t (j : W) := j ∈ A ∨ (j ∉ A ∧ j ∉ B ∧ ∃ i ∈ A, Corner R x i j)
  have step : ∀ ⦃i j⦄, Corner R x i j → t i → t j := by
    intro i j c h
    by_cases g : j ∈ A
    · exact .inl g
    have r := across c tri
    rcases h with l|⟨ma,mb,k⟩
    · exact .inr ⟨g,fun p => cut l p r,i,l,c⟩
    by_cases n : j ∈ B
    · exact (no ⟨i,ma,mb,k,j,n,c⟩).elim
    obtain ⟨m,d,_⟩ := c
    exact (gap m d ma mb g n r).elim
  exact (spin cyclic t e f (.inl a) step).elim
    (fun s => Set.disjoint_left.mp apart s b) (fun s => s.2.1 b)

end
end FourColor.Augment.Local.Port.Dual.Moment.RingCut
