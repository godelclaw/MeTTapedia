import MettapediaFourColor.LocalPortFloodTie

/-!
# Reflect an entire choice of marked seams
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


variable {n k : ℕ} [NeZero k] {L : Layout n k} {A : Set (Fin k)}
variable {t : Index n} {s : Fin k}

theorem Axis.twin (sym : Axis L t s) {i : Fin k} (a : Twin L i) : Twin L (s - i) := by
  obtain ⟨x,y,n,p,q⟩ := a
  exact ⟨t-x,t-y,fun h => n (sub_right_inj.mp h),sym _ _ p,sym _ _ q⟩

theorem Near.reflect_back {i j : Fin k} (r : Near (s - i) j) : Near i (s - j) := by
  simpa only [sub_sub_cancel] using r.reflect s

theorem Axis.tie (sym : Axis L t s) (a : Tie L A) : Tie L {i | s - i ∈ A} := by
  obtain ⟨h,rank⟩ := a.order
  refine ⟨?_,?_,⟨fun i => h (s - i),?_⟩,?_,?_,sym.play a.play⟩
  · intro j p q
    apply a.gap (s-(j+1)) q
    rwa [show s-(j+1)+1 = s - j by abel]
  · intro i x
    rcases a.early (s - i) x with w|⟨j,l,n,r⟩|⟨b,c,m,p,q,u,v⟩
    · exact .inl (by simpa only [sub_sub_cancel] using sym.twin w)
    · exact .inr (.inl ⟨s - j,l.reflect_back,by simpa using n,sym.twin r⟩)
    exact .inr (.inr ⟨s-b,s-c,fun e => m (sub_right_inj.mp e),
      by simpa using p,by simpa using q,u.reflect_back,v.reflect_back⟩)
  · intro b m i j u v
    have turn {k'} (e : Forward (fun i => s - i ∈ A) (fun i => h (s - i)) b k') :
        Forward (· ∈ A) h (s-b) (s-k') := by
      obtain ⟨l,c,q,r,x,z⟩ := e
      exact ⟨l.reflect s,s-c,q,fun y => r (sub_right_inj.mp y),x,z.reflect s⟩
    exact sub_right_inj.mp (rank _ m _ _ (turn u) (turn v))
  · intro j m
    simpa only [sub_sub_cancel] using sym.twin (a.pins (s - j) m)
  intro j m
  obtain ⟨b,c,n,u,v,x,y⟩ := a.sides (s - j) m
  exact ⟨s-b,s-c,fun e => n (sub_right_inj.mp e),u.reflect_back,v.reflect_back,
    by simpa using x,by simpa using y⟩

def AtSeam (L : Layout n k) (j : Fin k) := ∃ A, Tie L A ∧ j ∈ A

theorem Tie.at_either (a : Tie L A) (sym : Axis L t s)
    {j} (e : j ∈ A ∨ s - j ∈ A) : AtSeam L j := by
  rcases e with m|m
  · exact ⟨_,a,m⟩
  exact ⟨_,sym.tie a,m⟩

/-- Cover both ends of each pentagonal petal. -/
def AllShort (L : Layout n k) :=
  ∀ i j, L.width i = 1 → L.Joined i j → AtSeam L j

end Flood

end
end FourColor.Augment.Local.Port.Height
