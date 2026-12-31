import MettapediaFourColor.LocalSupportSwitch

/-!
# Selecting one phase from a two-colour exterior on each circuit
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

variable {z : Sym2 V → Ink} {a : V → Ink}

/-- A missing gap colour may vary with the alternating component. -/
def Omitted (G F H : SimpleGraph V) (z : Sym2 V → Ink) :=
  ∀ i, ∃ c : Ink, c ≠ 0 ∧ ∀ j, (F ⊔ H).Reachable i j →
    ∀ k, (G \ (F ⊔ H)).Adj j k → z s(j, k) ≠ c

structure Choice (F H : SimpleGraph V) (z : Sym2 V → Ink) (a : V → Ink) : Prop where
  nz : ∀ i, a i ≠ 0
  same : ∀ ⦃i j⦄, (F ⊔ H).Reachable i j → a i = a j
  inside : ∀ i, ∃ j, (F ⊔ H).Adj i j ∧ z s(i, j) = a i

variable [Fintype V] [DecidableRel G.Adj]

theorem Omitted.choose (o : Omitted G F H z) (g : Geometry G) (s : Sound G z) :
    ∃ a, Choice F H z a := by
  choose c nz gap using o
  let a := fun i => c (base (F ⊔ H) i)
  refine ⟨a,fun i => nz _,fun _ _ r => congrArg c (same_base r),?_⟩
  intro i
  obtain ⟨j,e,h⟩ := (s.full g (nz (base (F ⊔ H) i))).hit i
  have eq : z s(i, j) = a i := h.resolve_left (s.2 e)
  exact ⟨j,Classical.byContradiction fun p =>
    gap _ i (to_base _ i).symm j ⟨e,p⟩ eq,eq⟩

theorem Choice.phase (c : Choice F H z a) (g : Geometry G) (s : Sound G z)
    (m : Local.Full G F) (n : Local.Full G H) :
    ∃ S, Whole F H S ∧ ∀ ⦃i j⦄, (sew S H F).Adj i j → z s(i, j) = a i := by
  let R := fun i => ∃ j, H.Adj i j ∧ z s(i, j) = a i
  have step {i j} (e : (F ⊔ H).Adj i j) (p : R i) : R j := by
    obtain ⟨u,h,v⟩ := p
    have eq := c.same e.reachable
    rcases e with f|t
    · obtain ⟨k,d,b⟩ := c.inside j
      rcases d with d|d
      · have ki := m.unique d f.symm
        subst k
        have r : j = u := by
          have bv : z s(i, j) = a i := by rw [Sym2.eq_swap,b,eq]
          exact (s.full g (c.nz i)).unique ⟨m.sub f,.inr bv⟩
            ⟨n.sub h,.inr v⟩
        subst u
        exact ⟨_,h.symm,b⟩
      exact ⟨_,d,b⟩
    obtain rfl := n.unique h t
    exact ⟨_,t.symm, by rw [Sym2.eq_swap,v,eq]⟩
  have cl : Whole F H R := by
    intro i j r
    rw [reachable_iff_reflTransGen] at r
    induction r with
    | refl => exact id
    | tail _ e ih => exact fun p => step e (ih p)
  refine ⟨R,cl,?_⟩
  rintro i j (⟨p,h⟩|⟨p,f⟩)
  · have yes : R i := p.elim id fun t => cl (Adj.reachable (.inr h.symm)) t
    obtain ⟨k,d,v⟩ := yes
    rw [n.unique h d]
    exact v
  obtain ⟨k,d,v⟩ := c.inside i
  rcases d with d|d
  · rw [m.unique f d]
    exact v
  exact False.elim (p (.inl ⟨_,d,v⟩))

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
