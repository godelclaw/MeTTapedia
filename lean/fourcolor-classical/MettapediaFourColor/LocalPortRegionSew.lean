import MettapediaFourColor.LocalPortRegionNinePivot

/-!
# What must agree across a cut

A local matching covers each vertex on its side exactly once. Only
edges incident to that side are observed. To sew the two matchings
it suffices that they select the same edges of the cut. The graph
can have any size and the shores need not be connected.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
open SimpleGraph
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V : Type} {K F H M N L J : SimpleGraph V} {S : V → Prop} {x y : V} {b : Bool}

structure PortEdge (K : SimpleGraph V) (S : V → Prop) where
  src : V
  dst : V
  edge : K.Adj src dst
  left : S src
  right : ¬ S dst

abbrev Mask (K : SimpleGraph V) (S : V → Prop) := PortEdge K S → Prop

def read (M : SimpleGraph V) : Mask K S := fun p => M.Adj p.src p.dst

def Here (S : V → Prop) (b : Bool) (x : V) := S x ↔ b = true

/-- Count a crossing edge on the left, exactly once. -/
def Own (S : V → Prop) (b : Bool) (x y : V) := (S x ∨ S y) ↔ b = true

structure Covers (K : SimpleGraph V) (S : V → Prop) (b : Bool) (M : SimpleGraph V) : Prop where
  sub : ∀ ⦃i j⦄, Here S b i → M.Adj i j → K.Adj i j
  unique : ∀ ⦃i j k⦄, Here S b i → M.Adj i j → M.Adj i k → j = k
  hit : ∀ i, Here S b i → ∃ j, M.Adj i j

theorem covers (m : Local.Full K M) : Covers K S b M :=
  ⟨fun _ _ _ e => m.sub e,fun _ _ _ _ e f => m.unique e f,fun i _ => m.hit i⟩

def sew (S : V → Prop) (L J : SimpleGraph V) : SimpleGraph V where
  Adj i j := ((S i ∨ S j) ∧ L.Adj i j) ∨ (¬ (S i ∨ S j) ∧ J.Adj i j)
  symm := by
    constructor
    intro i j h
    rw [show S j ∨ S i ↔ S i ∨ S j from or_comm]
    exact h.imp (fun v => ⟨v.1,v.2.symm⟩) (fun v => ⟨v.1,v.2.symm⟩)
  loopless := ⟨fun _ h => h.elim (fun v => v.2.ne rfl) (fun v => v.2.ne rfl)⟩

def Agrees (S : V → Prop) (b : Bool) (F H : SimpleGraph V) :=
  ∀ ⦃i j⦄, Here S b i → (F.Adj i j ↔ H.Adj i j)

theorem left : Agrees S true (sew S L J) L := by
  intro i j h
  have a : S i := h.mpr rfl
  simp [sew,a]

theorem right (l : Covers K S true L) (r : Covers K S false J)
    (same : (read L : Mask K S) = read J) : Agrees S false (sew S L J) J := by
  intro i j h
  have a : ¬ S i := by simpa [Here] using h
  by_cases z : S j
  · have eq : L.Adj i j ↔ J.Adj i j := by
      by_cases e : K.Adj j i
      · have d : L.Adj j i = J.Adj j i := congrFun same ⟨_,_,e,z,a⟩
        exact ⟨fun t => (d ▸ t.symm : J.Adj j i).symm,fun t => (d.symm ▸ t.symm : L.Adj j i).symm⟩
      exact iff_of_false (fun t => e (l.sub (by simpa [Here] using z) t.symm))
        (fun t => e (r.sub h t).symm)
    simpa [sew,z] using eq
  simp [sew,a,z]

theorem Covers.transport (m : Covers K S b M) (eq : Agrees S b F M) :
    Covers K S b F := by
  refine ⟨fun _ _ i e => m.sub i ((eq i).mp e),
    fun _ _ _ i e f => m.unique i ((eq i).mp e) ((eq i).mp f),?_⟩
  intro i h
  obtain ⟨j,e⟩ := m.hit i h
  exact ⟨_,(eq h).mpr e⟩

theorem join (l : Covers K S true L) (r : Covers K S false J)
    (same : (read L : Mask K S) = read J) : Local.Full K (sew S L J) := by
  have all (i : V) : ∃ b, Here S b i ∧ Covers K S b (sew S L J) := by
    by_cases h : S i
    · exact ⟨true,by simpa [Here] using h,l.transport left⟩
    exact ⟨false,by simpa [Here] using h,r.transport (right l r same)⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j e
    obtain ⟨_,h,c⟩ := all i
    exact c.sub h e
  · intro i j k e f
    obtain ⟨_,h,c⟩ := all i
    exact c.unique h e f
  intro i
  obtain ⟨_,h,c⟩ := all i
  exact c.hit _ h

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
