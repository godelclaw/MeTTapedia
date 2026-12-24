import MettapediaFourColor.LocalPortRegionRecover

/-!
# Sharing a shorter boundary history

Omit the same port for every matching, including the final disjoint
one. Once the two compressed histories agree, parity recovers the
whole history and ordinary gluing applies.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
open SimpleGraph
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V : Type} {K F H M N L J : SimpleGraph V} {S : V → Prop} {x y : V} {b : Bool}

open Mettapedia.GraphTheory.FourColor
variable {c : Bool} {p : PortEdge K S} {out alt : Mask K S} {u v : Steps K S}

def compact (p : PortEdge K S) (u : Steps K S) :=
  u.map fun z => (drop p z.1,z.2)

variable [Fintype V]

theorem unique_history (f : Local.Full K F)
    (l : Accept K S b out L u) (r : Accept K S c alt J v)
    (same : compact p u = compact p v) (last : drop p out = drop p alt) :
    u = v ∧ out = alt := by
  induction u generalizing L J v with
  | nil =>
    cases v with
    | cons => simp [compact] at same
    | nil =>
      rw [Accept] at l r
      obtain ⟨_,x,rfl,_⟩ := l
      obtain ⟨_,y,rfl,_⟩ := r
      exact ⟨rfl,recover f x y last⟩
  | cons a u ih =>
    cases v with
    | nil => simp [compact] at same
    | cons d v =>
      obtain ⟨m,e⟩ := a
      obtain ⟨n,t⟩ := d
      have splitEq : (drop p m = drop p n ∧ e = t) ∧ compact p u = compact p v := by
        simpa [compact] using same
      rw [Accept] at l r
      obtain ⟨_,hl,rfl,_,a⟩ := l
      obtain ⟨_,hr,rfl,_,q⟩ := r
      have now := recover f hl hr splitEq.1.1
      obtain ⟨tail,done⟩ := ih a q splitEq.2
      exact ⟨by rw [now,splitEq.1.2,tail],done⟩

def Fits (K : SimpleGraph V) (S : V → Prop) (p : PortEdge K S) (F : SimpleGraph V) :=
  ∃ (out alt : Mask K S) (u v : Steps K S),
    Accept K S true out F u ∧ Accept K S false alt F v ∧
    compact p u = compact p v ∧ drop p out = drop p alt

theorem fits_iff (p : PortEdge K S) (f : Local.Full K F) :
    Fits K S p F ↔ ∃ M, Travel K F M ∧ Ready K M := by
  rw [travel_iff S f]
  constructor
  · rintro ⟨o,w,i,j,l,r,a,d⟩
    obtain ⟨rfl,rfl⟩ := unique_history f l r a d
    exact ⟨_,_,l,r⟩
  rintro ⟨o,i,l,r⟩
  exact ⟨o,o,i,i,l,r,rfl,rfl⟩

variable [DecidableRel K.Adj]

theorem Fits.gain {q : V → F2} {U : Finset V} (g : Geometry K)
    (state : Narrow K q U) (f : Local.Full K F) (h : Fits K S p F) :
    ∃ r, Better K q r :=
  ((travel_iff S f).mp ((fits_iff p f).mp h)).gain g state f

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
