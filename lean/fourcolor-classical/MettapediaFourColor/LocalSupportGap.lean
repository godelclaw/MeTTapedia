import MettapediaFourColor.LocalSupportSwitch

/-!
# Lifting one gap assignment through all the omitted pairs
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

attribute [local instance] Classical.propDecidable
open Region.Cut
variable {V : Type} {G F H M : SimpleGraph V} {S : V → Prop} {i j : V}

/-- The gap edges are the edges left out by both owners. Their values
propagate through skipped pairs of vertices along H. The last condition
is a single palette choice over a whole alternating circuit. -/
structure Gaps (G F H : SimpleGraph V) (b : Sym2 V → Ink) (t : V → Ink) : Prop where
  blank : ∀ ⦃i j⦄, (F ⊔ H).Adj i j → b s(i,j) = 0
  gap : ∀ ⦃i j⦄, (G \ (F ⊔ H)).Adj i j → b s(i,j) ≠ 0
  load : Boundary G b t
  along : ∀ ⦃i j⦄, H.Adj i j → t i = t j
  palette : ∀ i, ∃ a : Ink, a ≠ 0 ∧ ∀ j, (F ⊔ H).Reachable i j →
    (mark F H j ↔ a = t j)

def put (F : SimpleGraph V) (a : V → Ink) : Sym2 V → Ink :=
  Sym2.lift ⟨fun i j => if F.Adj i j ∧ a i = a j then a i else 0,
    fun i j => by
      dsimp only
      by_cases e : F.Adj i j
      · by_cases d : a i = a j
        · simp [e,e.symm,d]
        simp [e,e.symm,d,Ne.symm d]
      have h : ¬ F.Adj j i := fun z => e z.symm
      simp [e,h]⟩

theorem put_at {a : V → Ink} (h : ∀ ⦃i j⦄, F.Adj i j → a i = a j) (i j) :
    put F a s(i,j) = if F.Adj i j then a i else 0 := by
  change (if F.Adj i j ∧ a i = a j then a i else 0) = _
  by_cases r : F.Adj i j
  · simp [r,h r]
  simp [r]

variable [Fintype V] [DecidableRel G.Adj]

theorem put_load (g : Geometry G) (m : Local.Full G F) {a : V → Ink}
    (h : ∀ ⦃i j⦄, F.Adj i j → a i = a j) : Boundary G (put F a) a := by
  intro i j k l ij ik il jk jl kl
  obtain ⟨u,r⟩ := m.hit i
  have lab (v) : put F a s(i,v) = if v = u then a i else 0 := by
    have e : F.Adj i v ↔ v = u := ⟨fun z => m.unique z r,fun z => z.symm ▸ r⟩
    rw [put_at h,e]
  rw [lab,lab,lab]
  rcases list_three g ij ik il jk jl kl _ (m.sub r) with rfl|rfl|rfl <;>
    simp [jk,jl,kl,jk.symm,jl.symm,kl.symm]

variable {b : Sym2 V → Ink} {t : V → Ink}

/-- A lift prescribes the given gap colours and puts the same colour
on all F-edges of any alternating component. -/
def Lift (G F H : SimpleGraph V) (b z : Sym2 V → Ink) :=
  Sound G z ∧ (∀ ⦃i j⦄, (G \ (F ⊔ H)).Adj i j → z s(i,j) = b s(i,j)) ∧
  ∀ ⦃i j k l⦄, F.Adj i j → F.Adj k l → (F ⊔ H).Reachable i k → z s(i,j) = z s(k,l)

theorem lift (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H)
    (w : Gaps G F H b t) : ∃ z, Lift G F H b z := by
  choose c nz ok using w.palette
  let a := fun i => c (base (F ⊔ H) i)
  have hits (i) : mark F H i ↔ a i = t i := ok _ i (to_base _ i).symm
  have agree {i j} (r : (F ⊔ H).Reachable i j) : a i = a j := congrArg c (same_base r)
  have left : ∀ ⦃i j⦄, F.Adj i j → a i = a j :=
    fun _ _ e => agree (Adj.reachable (.inl e))
  have right : ∀ ⦃i j⦄, H.Adj i j → (a+t) i = (a+t) j :=
    fun _ _ e => congrArg₂ (· + ·) (agree (Adj.reachable (.inr e))) (w.along e)
  let z := b + put F a + put H (a+t)
  have flow : Boundary G z 0 := by
    have l := (w.load.add (put_load g m left)).add (put_load g n right)
    rw [cancel_ends, show t + t = 0 from funext fun _ => ink_twice _] at l
    exact l
  have readF (i j) (e : F.Adj i j) : z s(i,j) = a i := by
    simp only [z,Pi.add_apply,put_at left,put_at right,
      w.blank (.inl e),zero_add,ite_eq_left e]
    by_cases h : H.Adj i j
    · have eq := (hits i).mp ⟨_,e,h⟩
      simp [h,eq]
    simp [h]
  have readR : ∀ ⦃i j⦄, (G \ (F ⊔ H)).Adj i j → z s(i,j) = b s(i,j) := by
    intro i j e
    have neg := not_or.mp (show ¬(F.Adj i j ∨ H.Adj i j) from e.2)
    simp [z,put_at left,put_at right,neg.1,neg.2]
  refine ⟨z,⟨flow,?_⟩,readR,fun i j k l u v r =>
    (readF i j u).trans ((agree r).trans (readF k l v).symm)⟩
  intro i j e
  by_cases u : F.Adj i j
  · rw [readF i j u]
    exact nz _
  by_cases v : H.Adj i j
  · have ne : a i ≠ t i := fun eq => by
      obtain ⟨k,s,r⟩ := (hits i).mpr eq
      exact u (n.unique r v ▸ s)
    simpa [z,put_at left,put_at right,u,v,w.blank (.inr v),ink_zero] using ne
  have off : (G \ (F ⊔ H)).Adj i j := ⟨e,not_or.mpr ⟨u,v⟩⟩
  rw [readR off]
  exact w.gap off

theorem finish (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H)
    (w : Gaps G F H b t) : TaitColorable G := by
  obtain ⟨_,z,_⟩ := lift g m n w
  obtain ⟨l,_,r,d⟩ := z.ready g (a := (1,0)) (b := (0,1))
    (by decide) (by decide) (by decide)
  exact duet_finish g l r d

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
