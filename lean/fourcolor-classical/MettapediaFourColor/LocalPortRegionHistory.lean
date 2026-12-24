import MettapediaFourColor.LocalPortRegionOverlapBit

/-!
# One boundary history for every change

A history lists the crossing choices of the successive matchings,
one bit per change for the location of the overlap, and the crossing
choices of the final disjoint witness. Each side must realize the
entire list in order. Neither side supplies a whole-graph path.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
open SimpleGraph
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V : Type} {K F H M N L J : SimpleGraph V} {S : V → Prop} {x y : V} {b : Bool}

abbrev Steps (K : SimpleGraph V) (S : V → Prop) := List (Mask K S × Bool)

def Accept (K : SimpleGraph V) (S : V → Prop) (b : Bool) (out : Mask K S) :
    SimpleGraph V → Steps K S → Prop
  | M, [] => ∃ T, Covers K S b T ∧ read T = out ∧ NoneOn S b M T
  | M, (w,c) :: tail =>
    ∃ N, Covers K S b N ∧ read N = w ∧ Pay S b c M N ∧ Accept K S b out N tail

def Finish (K : SimpleGraph V) : SimpleGraph V → ℕ → Prop
  | M, 0 => Ready K M
  | M, n+1 => ∃ N, Wall.Next K M N ∧ Finish K N n

variable {out : Mask K S} {steps : Steps K S} {n : ℕ}

theorem Agrees.self : Agrees S b F F := fun _ _ _ => Iff.rfl

theorem Accept.transport (run : Accept K S b out M steps) (eq : Agrees S b F M) :
    Accept K S b out F steps := by
  rcases steps with _|⟨⟨w,c⟩,l⟩
  · rw [Accept] at run ⊢
    obtain ⟨T,h,a,e⟩ := run
    exact ⟨T,h,a,e.transport eq .self⟩
  rw [Accept] at run ⊢
  obtain ⟨N,h,a,p,r⟩ := run
  exact ⟨N,h,a,p.transport eq .self,r⟩

theorem assemble (f : Local.Full K F) (l : Accept K S true out F steps)
    (r : Accept K S false out F steps) : Finish K F steps.length := by
  induction steps generalizing F with
  | nil =>
    rw [Accept] at l r
    obtain ⟨L,hl,el,dl⟩ := l
    obtain ⟨J,hr,er,dr⟩ := r
    have same := el.trans er.symm
    exact ⟨f,_,join hl hr same,
      disjoint (dl.transport .self left) (dr.transport .self (right hl hr same))⟩
  | cons a steps ih =>
    obtain ⟨w,c⟩ := a
    rw [Accept] at l r
    obtain ⟨L,hl,el,pl,tl⟩ := l
    obtain ⟨J,hr,er,pr,tr⟩ := r
    have same := el.trans er.symm
    have m := join hl hr same
    have q := right hl hr same
    exact ⟨_,settle f m (pl.transport .self left) (pr.transport .self q),
      ih m (tl.transport left) (tr.transport q)⟩

theorem record (S : V → Prop) (h : Finish K F n) :
    ∃ (out : Mask K S) (steps : Steps K S), steps.length = n ∧ ∀ b, Accept K S b out F steps := by
  induction n generalizing F with
  | zero =>
    obtain ⟨_,T,m,e⟩ := (show Ready K F from h)
    refine ⟨read T,[],rfl,fun b => ?_⟩
    rw [Accept]
    exact ⟨T,covers m,rfl,fun i j _ => e i j⟩
  | succ n ih =>
    rw [Finish] at h
    obtain ⟨N,⟨x,y,p⟩,t⟩ := h
    obtain ⟨out,steps,d,r⟩ := ih t
    obtain ⟨c,q⟩ := receipt (S := S) p
    refine ⟨out,(read N,c)::steps,by simp [d],fun b => ?_⟩
    rw [Accept]
    exact ⟨N,covers p.second,rfl,q b,r b⟩

theorem finish_iff (S : V → Prop) (f : Local.Full K F) :
    Finish K F n ↔ ∃ (out : Mask K S) (steps : Steps K S), steps.length = n ∧
      Accept K S true out F steps ∧ Accept K S false out F steps := by
  constructor
  · intro h
    obtain ⟨o,s,e,q⟩ := record S h
    exact ⟨o,s,e,q true,q false⟩
  rintro ⟨o,s,rfl,l,r⟩
  exact assemble f l r

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
