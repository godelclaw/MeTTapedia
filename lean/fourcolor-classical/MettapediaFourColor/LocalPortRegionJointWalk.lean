import MettapediaFourColor.LocalPortRegionHistory

/-!
# Exact composition of finite walks of arbitrary length

Both sides receive the same starting matching. They may independently
choose the rest of their witnesses, provided the whole cut history
agrees. The two directions relate this test to actual Travel and Ready,
without assuming a bound on the number of moves.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V : Type} {K F H M N L J : SimpleGraph V} {S : V → Prop} {x y : V} {b : Bool}

variable {n : ℕ}

theorem Finish.travel (h : Finish K M n) (prior : Travel K F M) :
    ∃ T, Travel K F T ∧ Ready K T := by
  induction n generalizing M with
  | zero => exact ⟨_,prior,h⟩
  | succ n ih =>
    rw [Finish] at h
    obtain ⟨N,⟨x,y,p⟩,s⟩ := h
    exact ih s (.step prior p)

theorem prepend (t : Travel K F M) (h : Finish K M n) : ∃ k, Finish K F k := by
  induction t generalizing n with
  | start => exact ⟨_,h⟩
  | step t p ih =>
    apply ih (n := n+1)
    rw [Finish]
    exact ⟨_,⟨_,_,p⟩,h⟩

def Compatible (K : SimpleGraph V) (S : V → Prop) (F : SimpleGraph V) :=
  ∃ (out : Mask K S) (steps : Steps K S),
    Accept K S true out F steps ∧ Accept K S false out F steps

theorem travel_iff (S : V → Prop) (f : Local.Full K F) :
    (∃ M, Travel K F M ∧ Ready K M) ↔ Compatible K S F := by
  constructor
  · rintro ⟨M,t,q⟩
    obtain ⟨k,h⟩ := prepend (n := 0) t q
    obtain ⟨o,s,_,l,r⟩ := (finish_iff S f).mp h
    exact ⟨o,s,l,r⟩
  rintro ⟨o,s,l,r⟩
  exact (assemble f l r).travel .start

theorem exact_two (S : V → Prop) (f : Local.Full K F) :
    Wall.Twice K F ↔ ∃ (out : Mask K S) (steps : Steps K S), steps.length ≤ 2 ∧
      Accept K S true out F steps ∧ Accept K S false out F steps := by
  have once (M : SimpleGraph V) :
      Wall.Once K M ↔ Finish K M 0 ∨ Finish K M 1 := by
    simp only [Wall.Once,Finish]
  have two : Wall.Twice K F ↔ ∃ n ≤ 2, Finish K F n := by
    constructor
    · rintro (q|⟨M,m,h⟩)
      · rcases (once _).mp q with h|h
        · exact ⟨0,by decide,h⟩
        exact ⟨1,by decide,h⟩
      rcases (once _).mp h with t|t
      · exact ⟨1,by decide,M,m,t⟩
      exact ⟨2,by decide,M,m,t⟩
    rintro ⟨n,h,q⟩
    have e : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases e with rfl|rfl|rfl
    · exact .inl (.inl q)
    · exact .inl (.inr q)
    rw [Finish] at q
    obtain ⟨M,p,t⟩ := q
    exact .inr ⟨M,p,.inr t⟩
  rw [two]
  constructor
  · rintro ⟨n,h,q⟩
    obtain ⟨o,s,e,l,r⟩ := (finish_iff S f).mp q
    exact ⟨o,s,e.trans_le h,l,r⟩
  rintro ⟨o,s,h,l,r⟩
  exact ⟨_,h,assemble f l r⟩

variable [Fintype V] [DecidableRel K.Adj]

theorem Compatible.colour (g : Geometry K) (f : Local.Full K F) (h : Compatible K S F) :
    TaitColorable K := by
  obtain ⟨_,_,a,_,b,t⟩ := (travel_iff S f).mpr h
  exact duet_finish g a b t

theorem Compatible.gain {p : V → F2} {U : Finset V} (g : Geometry K)
    (state : Narrow K p U) (f : Local.Full K F) (h : Compatible K S F) :
    ∃ q, Better K p q := gain_of_tait g state (h.colour g f)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
