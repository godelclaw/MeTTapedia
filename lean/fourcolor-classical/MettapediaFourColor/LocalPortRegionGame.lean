import MettapediaFourColor.LocalPortRegionSplit

/-!
# An adaptive game on the odd regions

A challenger specifies any test still missed. The reply must take
a minimal side across a change of that test and retire every face
on the side. The challenger can change tests after every move.

The game has an exact meaning even for a prescribed set of allowed
faces. Its strategy can aim at any successful matching available
inside this set. No test order or repeated use of faces is needed.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
variable {A B : Face D → F2} {S : Finset (Face D)} {n : ℕ}

def Feasible (D : Data K) (M : SimpleGraph V) (S : Finset (Face D)) :=
  ∃ B, side B ⊆ S ∧ Legal D M B ∧ Clean D (move D M B)

def Win (D : Data K) : ℕ → SimpleGraph V → Finset (Face D) → Prop
  | 0, M, _ => Clean D M
  | n+1, M, S => ∀ p, Demand D p → Flat D M p →
      ∃ A, Exit M p A ∧ side A ⊆ S ∧ Win D n (move D M A) (S \ side A)

include sphere g in
theorem Feasible.reply (h : Feasible D M S) (m : Local.Full K M)
    (a : Demand D p) (s : Flat D M p) :
    ∃ A, Exit M p A ∧ side A ⊆ S ∧ Feasible D (move D M A) (S \ side A) := by
  obtain ⟨B,sub,l,t⟩ := h
  obtain ⟨A,r,v⟩ := smaller_exit s l (a.forces t)
  obtain ⟨u,w,z⟩ := split_move sphere g m l r.legal v
  refine ⟨A,r,v.trans sub,A+B,?_,u,by rw [z]; exact t⟩
  rw [w]
  intro f b
  exact Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp b).1,(Finset.mem_sdiff.mp b).2⟩

include sphere g in
theorem Feasible.play (h : Feasible D M S) (m : Local.Full K M) (fuel : S.card ≤ n) :
    Win D n M S := by
  induction n generalizing M S with
  | zero =>
    rw [Win,clean_iff_hits]
    intro p a
    apply hits_iff.mpr
    intro s
    obtain ⟨_,r,v,_⟩ := h.reply sphere g m a s
    have := Finset.card_pos.mpr (r.nonempty.mono v)
    omega
  | succ n ih =>
    rw [Win]
    intro p a s
    obtain ⟨A,r,v,b⟩ := h.reply sphere g m a s
    refine ⟨A,r,v,ih b ((legal_move sphere g m).mp r.legal) ?_⟩
    rw [Finset.card_sdiff_of_subset v]
    have := Finset.card_pos.mpr r.nonempty
    omega

include sphere g in
theorem done (m : Local.Full K M) (t : Clean D M) : Feasible D M S := by
  refine ⟨0,?_,(legal_move sphere g m).mpr (by rw [stay]; exact m),by rw [stay]; exact t⟩
  simp [side]

include sphere g in
theorem Win.join (h : Win D n M S) (m : Local.Full K M) : Feasible D M S := by
  induction n generalizing M S with
  | zero => exact done sphere g m h
  | succ n ih =>
    by_cases ok : Clean D M
    · exact done sphere g m ok
    rw [clean_iff_hits] at ok
    push Not at ok
    obtain ⟨p,a,b⟩ := ok
    obtain ⟨A,r,u,t⟩ := h p a (not_not.mp (mt hits_iff.mpr b))
    have v := (legal_move sphere g m).mp r.legal
    obtain ⟨B,w,l,c⟩ := ih t v
    refine ⟨A+B,side_sum.trans (Finset.union_subset u (w.trans Finset.sdiff_subset)),
      (legal_move sphere g m).mpr ?_,?_⟩
    · rw [← compose]
      exact (legal_move sphere g v).mp l
    rw [← compose]
    exact c

include sphere g in
theorem game (m : Local.Full K M) (fuel : S.card ≤ n) :
    Win D n M S ↔ Feasible D M S :=
  ⟨fun h => h.join sphere g m,fun h => h.play sphere g m fuel⟩

include sphere g in
theorem Win.gain (h : Win D n M S) (m : Local.Full K M)
    {z : V → F2} {U : Finset V} (state : Narrow K z U) :
    ∃ t, Better K z t := by
  obtain ⟨B,_,l,c⟩ := h.join sphere g m
  exact l.gain sphere g m c state


end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
