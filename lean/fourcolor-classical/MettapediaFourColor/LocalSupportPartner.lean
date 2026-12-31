import MettapediaFourColor.LocalSupportPhase
import MettapediaFourColor.LocalSupportSafe

/-!
# For a single shared edge the spare colour is free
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

variable {z : Sym2 V → Ink} {x y : V}

theorem shared_spare (p : Partner G F H x y) {z : Sym2 V → Ink} : Spare F H z := by
  obtain ⟨u,nz,d⟩ :=
    (show ∀ v : Ink, ∃ u : Ink, u ≠ 0 ∧ v ≠ u by decide +kernel) (z s(x,y))
  refine ⟨_,nz,?_⟩
  intro i j f h
  rw [(p.shared _ _).mp ⟨f,h⟩]
  exact d

theorem mark_iff (p : Partner G F H x y) : mark F H i ↔ i = x ∨ i = y := by
  constructor
  · rintro ⟨j,f,h⟩
    have e := (p.shared i j).mp ⟨f,h⟩
    exact (Sym2.eq_iff.mp e).imp And.left And.left
  rintro (rfl|rfl)
  · exact ⟨_,p.mark⟩
  exact ⟨_,p.rev.mark⟩

theorem same_mark (m : Local.Full G F) (n : Local.Full G H)
    (r : (F ⊔ H).Reachable i j) (p : mark F H i) : mark F H j := by
  rw [reachable_iff_reflTransGen] at r
  induction r with
  | refl => exact p
  | tail _ e ih =>
    obtain ⟨k,s,t⟩ := ih
    rcases e with f|h
    · obtain rfl := m.unique s f
      exact ⟨_,f.symm,t.symm⟩
    obtain rfl := n.unique t h
    exact ⟨_,s.symm,h.symm⟩

theorem tip_iff (m : Local.Full G F) (n : Local.Full G H) :
    Tip (F ⊔ H) i ↔ mark F H i := by
  constructor
  · rintro ⟨j,_,one⟩
    obtain ⟨k,f⟩ := m.hit i
    obtain ⟨l,h⟩ := n.hit i
    exact ⟨j,one k (.inl f) ▸ f,one l (.inr h) ▸ h⟩
  rintro ⟨j,f,h⟩
  exact ⟨j,.inl f,fun _ e => e.elim (fun d => m.unique d f) (fun d => n.unique d h)⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem pair_thin (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H) :
    Thin G (F ⊔ H) := by
  refine ⟨sup_le m.sub n.sub,?_⟩
  intro i
  obtain ⟨j,k,l,ij,ik,il,jk,jl,kl⟩ := three_at g i
  by_contra no
  have inside {w} (d : G.Adj i w) : F.Adj i w ∨ H.Adj i w :=
    Classical.byContradiction fun p => no ⟨_,d,p⟩
  rcases inside ij with a|a <;> rcases inside ik with b|b <;>
    rcases inside il with c|c <;>
    first | exact jk (m.unique a b) | exact jk (n.unique a b)
          | exact jl (m.unique a c) | exact jl (n.unique a c)
          | exact kl (m.unique b c) | exact kl (n.unique b c)

/-- A different omitted colour on every circuit gives exactly as much
freedom as a simultaneous phase switch. -/
theorem pair_palette (g : Geometry G) (p : Partner G F H x y) :
    CanSwitch G F H ↔ ∃ z, Sound G z ∧ Omitted G F H z := by
  rw [exact_switch g p.first p.second]
  exact ⟨fun ⟨_,s,h,_⟩ => ⟨_,s,h⟩,fun ⟨_,s,h⟩ => ⟨_,s,h,shared_spare p⟩⟩

theorem pressure (g : Geometry G) (p : Partner G F H x y)
    (stuck : ¬CanSwitch G F H) (s : Sound G z) :
    ∃ i, ∀ c : Ink, c ≠ 0 → ∃ j, (F ⊔ H).Reachable i j ∧
      ∃ k, (G \ (F ⊔ H)).Adj j k ∧ z s(j, k) = c := by
  have all : ¬ Omitted G F H z := fun o => stuck ((pair_palette g p).mpr ⟨_,s,o⟩)
  unfold Omitted at all
  push Not at all
  exact all

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
