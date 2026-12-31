import MettapediaFourColor.LocalSupportGap

/-!
# Freedom of a flow on a system of paths and circuits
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

/-- At each cubic star at least one edge is already prescribed. -/
structure Thin (G M : SimpleGraph V) : Prop where
  sub : M ≤ G
  out : ∀ i, ∃ j, (G \ M).Adj i j

def Tip (M : SimpleGraph V) (i : V) :=
  ∃ j, M.Adj i j ∧ ∀ k, M.Adj i k → k = j

def Shift (M : SimpleGraph V) (a : V → Ink) :=
  (∀ ⦃i j⦄, M.Adj i j → a i = a j) ∧ ∀ i, Tip M i → a i = 0

def Free (G M : SimpleGraph V) (d : Sym2 V → Ink) :=
  Boundary G d 0 ∧ ∀ ⦃i j⦄, (G \ M).Adj i j → d s(i, j) = 0

variable [Fintype V] [DecidableRel G.Adj]
  {a : V → Ink} {d : Sym2 V → Ink} {k : V}

theorem Thin.gap (h : Thin G M) (g : Geometry G)
    {l : V} (ij : G.Adj i j) (ik : G.Adj i k) (il : G.Adj i l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ¬M.Adj i j ∨ ¬M.Adj i k ∨ ¬M.Adj i l := by
  obtain ⟨v,e,p⟩ := h.out i
  rcases list_three g ij ik il jk jl kl _ e with rfl|rfl|rfl <;> tauto

theorem Thin.place (h : Thin G M) (g : Geometry G) (s : Shift M a) :
    Free G M (put M a) := by
  have zero {i j k l} (ij : G.Adj i j) (ik : G.Adj i k) (il : G.Adj i l)
      (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
      (u : M.Adj i j) (v : ¬M.Adj i k) (w : ¬M.Adj i l) : a i = 0 := by
    refine s.2 i ⟨_,u,?_⟩
    intro x e
    rcases list_three g ij ik il jk jl kl _ (h.sub e) with rfl|rfl|rfl
    · rfl
    · exact (v e).elim
    exact (w e).elim
  constructor
  · intro i j k l ij ik il jk jl kl
    have gap := h.gap g ij ik il jk jl kl
    simp only [put_at s.1, Pi.zero_apply]
    by_cases u : M.Adj i j <;> by_cases v : M.Adj i k <;> by_cases w : M.Adj i l
    · tauto
    · simp [u,v,w]
    · simp [u,v,w]
    · simp [u,v,w,zero ij ik il jk jl kl u v w]
    · simp [u,v,w]
    · simp [u,v,w,zero ik ij il jk.symm kl jl v u w]
    · simp [u,v,w,zero il ij ik jl.symm kl.symm jk w u v]
    simp [u,v,w]
  intro i j e
  rw [put_at s.1,ite_eq_right e.2]

omit [Fintype V] [DecidableRel G.Adj] in
theorem Thin.same (h : Thin G M) (z : Free G M d)
    (u : M.Adj i j) (v : M.Adj i k) : d s(i, j) = d s(i, k) := by
  by_cases jk : j = k
  · rw [jk]
  obtain ⟨l,e,w⟩ := h.out i
  have jl : j ≠ l := fun t => w (t ▸ u)
  have kl : k ≠ l := fun t => w (t ▸ v)
  have q := z.1 i j k l (h.sub u) (h.sub v) e jk jl kl
  rw [z.2 ⟨e,w⟩,add_zero,Pi.zero_apply] at q
  exact (ink_zero _ _).mp q

theorem Thin.split (h : Thin G M) (g : Geometry G) (z : Free G M d) :
    ∃ a, Shift M a ∧ ∀ ⦃i j⦄, M.Adj i j → d s(i, j) = a i := by
  let a := fun i => if e : ∃ j, M.Adj i j then d s(i, e.choose) else 0
  have read : ∀ ⦃i j⦄, M.Adj i j → d s(i, j) = a i := by
    intro i j u
    have e : ∃ j, M.Adj i j := ⟨j,u⟩
    rw [show a i = d s(i, e.choose) by simp [a,e]]
    exact h.same z u e.choose_spec
  refine ⟨a,⟨?_,?_⟩,read⟩
  · intro i j e
    rw [← read e,← read e.symm,Sym2.eq_swap]
  rintro i ⟨j,u,last⟩
  obtain ⟨x,y,k,ix,iy,ik,xy,xk,yk⟩ := three_at g i
  have off : ∀ ⦃w⦄, G.Adj i w → j ≠ w → d s(i, w) = 0 :=
    fun w e ne => z.2 ⟨e,fun r => ne (last w r).symm⟩
  have q := z.1 i _ _ _ ix iy ik xy xk yk
  rcases list_three g ix iy ik xy xk yk _ (h.sub u) with rfl|rfl|rfl
  · simpa only [Pi.zero_apply,read u,off iy xy,off ik xk,add_zero] using q
  · simpa only [Pi.zero_apply,read u,off ix xy.symm,off ik yk,zero_add,add_zero] using q
  simpa only [Pi.zero_apply,read u,off ix xk.symm,off iy yk.symm,zero_add] using q

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
