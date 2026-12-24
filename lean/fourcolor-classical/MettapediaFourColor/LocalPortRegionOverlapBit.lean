import MettapediaFourColor.LocalPortRegionSew

/-!
# Counting one shared edge with one bit

One side records an overlap and the other records none. Either
endpoint may name the shared edge. A crossing edge belongs to the
left for this count. No name of an interior vertex has to cross the cut.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
open SimpleGraph
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V : Type} {K F H M N L J : SimpleGraph V} {S : V → Prop} {x y : V} {b : Bool}

variable {c : Bool}

def NoneOn (S : V → Prop) (b : Bool) (F H : SimpleGraph V) :=
  ∀ ⦃i j⦄, Own S b i j → F.Adj i j → ¬ H.Adj i j

def OneOn (S : V → Prop) (b : Bool) (F H : SimpleGraph V) :=
  ∃ x y, Own S b x y ∧ F.Adj x y ∧ H.Adj x y ∧
    ∀ ⦃i j⦄, Own S b i j → F.Adj i j → H.Adj i j → s(i, j) = s(x, y)

def Pay (S : V → Prop) (b c : Bool) (F H : SimpleGraph V) :=
  if b = c then OneOn S b F H else NoneOn S b F H

theorem Agrees.owned (a : Agrees S b F H) (h : Own S b x y) : F.Adj x y ↔ H.Adj x y := by
  have t : Here S b x ∨ Here S b y := by
    cases b <;> simp [Here,Own] at * <;> tauto
  rcases t with t|t
  · exact a t
  exact ⟨fun e => ((a t).mp e.symm).symm,fun e => ((a t).mpr e.symm).symm⟩

theorem NoneOn.transport (a : NoneOn S b L J) (f : Agrees S b F L) (h : Agrees S b H J) :
    NoneOn S b F H :=
  fun _ _ z e d => a z ((f.owned z).mp e) ((h.owned z).mp d)

theorem Pay.transport (a : Pay S b c L J) (f : Agrees S b F L) (h : Agrees S b H J) :
    Pay S b c F H := by
  by_cases test : b = c
  · rw [Pay,ite_eq_left test] at a ⊢
    obtain ⟨i,j,z,e,d,u⟩ := a
    exact ⟨i,j,z,(f.owned z).mpr e,(h.owned z).mpr d,
      fun _ _ v l r => u v ((f.owned v).mp l) ((h.owned v).mp r)⟩
  rw [Pay,ite_eq_right test] at a ⊢
  exact a.transport f h

theorem disjoint (l : NoneOn S true F H) (r : NoneOn S false F H) :
    ∀ i j, F.Adj i j → ¬ H.Adj i j := by
  intro i j
  by_cases a : S i ∨ S j
  · exact l (by simpa [Own] using a)
  exact r (by simpa [Own] using a)

theorem paid (f : Local.Full K F) (h : Local.Full K H)
    (l : OneOn S b F H) (r : NoneOn S (!b) F H) : Wall.Next K F H := by
  obtain ⟨x,y,_,e,d,u⟩ := l
  refine ⟨x,y,f,h,f.sub e,fun i j => ⟨fun w => ?_,fun z => ?_⟩⟩
  · by_cases a : Own S b i j
    · exact u a w.1 w.2
    have q : Own S (!b) i j := by cases b <;> simp [Own] at * <;> tauto
    exact (r q w.1 w.2).elim
  rcases Sym2.eq_iff.mp z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨e,d⟩
  exact ⟨e.symm,d.symm⟩

theorem settle (f : Local.Full K F) (h : Local.Full K H)
    (l : Pay S true c F H) (r : Pay S false c F H) : Wall.Next K F H := by
  cases c
  · exact paid f h (b := false) r l
  exact paid f h (b := true) l r

theorem receipt (p : Partner K F H x y) :
    ∃ c, ∀ b, Pay S b c F H := by
  classical
  refine ⟨decide (S x ∨ S y),fun b => ?_⟩
  unfold Pay
  split
  · rename_i h
    exact ⟨x,y,by simp [Own,h],p.mark.1,p.mark.2,fun i j _ e d => (p.shared i j).mp ⟨e,d⟩⟩
  rename_i h
  intro i j u e d
  apply h
  rcases Sym2.eq_iff.mp ((p.shared i j).mp ⟨e,d⟩) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · cases b <;> simp [Own] at u ⊢ <;> tauto
  cases b <;> simp [Own] at u ⊢ <;> tauto

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
