import MettapediaFourColor.LocalSupportCover

/-!
# An exact parity test on the two halves of each alternating circuit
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

variable {d : Sym2 V → Ink}

def Both (U M : SimpleGraph V) (d : Sym2 V → Ink) (i : V) :=
  ∀ c : Ink, Bit (1, 0) c →
    ∃ j k, U.Reachable i j ∧ M.Adj j k ∧ d s(j, k) = c

def Mixed (F H : SimpleGraph V) (d : Sym2 V → Ink) (i : V) :=
  Both (F ⊔ H) F d i ∧ Both (F ⊔ H) H d i

theorem solve_bit {a b : Ink} (e : (F ⊔ H).Adj i j)
    (t : Bit (1, 0) (d s(i, j))) (w : (duet F H + d) s(i, j) = a + b)
    (r : a = (0, 1) ∨ a = (1, 0)) (v : Bit (1, 0) b) (no : ¬mark F H i) :
    (a = (0, 1) → F.Adj i j) ∧ (a = (1, 0) → H.Adj i j) ∧ d s(i, j) = b := by
  rw [Pi.add_apply,duet_read] at w
  have law : ∀ a b t x : Ink, (a = (0, 1) ∨ a = (1, 0)) → Bit (1, 0) b →
      Bit (1, 0) t → (x = (0, 1) ∨ x = (1, 0)) → x + t = a + b → x = a ∧ t = b := by
    unfold Bit
    decide +kernel
  rcases e with f|h
  · have nh : ¬H.Adj i j := fun h => no ⟨_,f,h⟩
    rw [ite_eq_left f,ite_eq_right nh] at w
    obtain ⟨rfl,z⟩ := law _ _ _ (0, 1) r v t (.inl rfl) w
    exact ⟨fun _ => f,fun p => False.elim ((by decide : (0, 1) ≠ ((1, 0) : Ink)) p),z⟩
  have nf : ¬F.Adj i j := fun f => no ⟨_,f,h⟩
  rw [ite_eq_left h,ite_eq_right nf] at w
  obtain ⟨rfl,z⟩ := law _ _ _ (1, 0) r v t (.inr rfl) w
  exact ⟨fun p => False.elim ((by decide : (1, 0) ≠ ((0, 1) : Ink)) p),fun _ => h,z⟩

theorem Saturated.mixed (m : Local.Full G F) (n : Local.Full G H)
    (p : Crossing G F H d) (s : Saturated F H (duet F H + d) i) : Mixed F H d i := by
  constructor
  · intro c v
    obtain ⟨j,k,r,e,h⟩ := s.2 ((0, 1) + c)
    have t := p.bit (show G.Adj j k from e.elim (fun f => m.sub f) (fun u => n.sub u))
    have no : ¬mark F H j := fun z => s.1 (same_mark m n r.symm z)
    obtain ⟨f,_,q⟩ := solve_bit e t h (.inl rfl) v no
    exact ⟨_,_,r,f rfl,q⟩
  intro c v
  obtain ⟨j,k,r,e,h⟩ := s.2 ((1, 0) + c)
  have t := p.bit (show G.Adj j k from e.elim (fun f => m.sub f) (fun u => n.sub u))
  have no : ¬mark F H j := fun z => s.1 (same_mark m n r.symm z)
  obtain ⟨_,f,q⟩ := solve_bit e t h (.inr rfl) v no
  exact ⟨_,_,r,f rfl,q⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem exact_crossing (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H) :
    CanSwitch G F H ↔ ∃ d, Crossing G F H d ∧ ¬∃ i, Mixed F H d i := by
  constructor
  · rintro ⟨S,cl,_,N,v,r⟩
    let d := inkOff N (1, 0)
    have yes {j k} (e : (sew S H F).Adj j k) : d s(j, k) = (1, 0) := by
      simp [d,inkOff,r j k e]
    refine ⟨d,⟨v.off g _,?_,?_⟩,?_⟩
    · intro i j _
      unfold Bit d inkOff
      split <;> simp
    · intro i j f h
      exact yes (by simp only [sew]; tauto)
    rintro ⟨i,u,w⟩
    by_cases h : S i
    · obtain ⟨j,k,e,f,z⟩ := w 0 (.inl rfl)
      exact (by decide : ((1, 0) : Ink) ≠ 0) ((yes (.inl ⟨.inl (cl e h),f⟩)).symm.trans z)
    obtain ⟨j,k,e,f,z⟩ := u 0 (.inl rfl)
    have no : ¬ (S j ∨ S k) := fun q => h (q.elim (cl e.symm)
      (cl (e.trans (Adj.reachable (.inl f))).symm))
    exact (by decide : ((1, 0) : Ink) ≠ 0) ((yes (.inr ⟨no,f⟩)).symm.trans z)
  rintro ⟨d,p,r⟩
  apply p.sufficient g m n
  exact fun ⟨_,q⟩ => r ⟨_,q.mixed m n p⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
