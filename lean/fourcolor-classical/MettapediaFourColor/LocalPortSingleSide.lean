import MettapediaFourColor.LocalPortPlateEliminate

/-!
# One half of a split at a time

At an opening the exterior chooses the other gap. Either half of the same
split may then be used. Keep the prior set fixed for both probes so a
request never needs the combined action.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Ternary.SingleSide

def answer (s : Axis) (i j : Fin (k + 1)) (m : ℕ) :=
  pass s i j s.2.1 s.2.2 m ||| pass s i j 0 s.1 m

theorem answer_sound {w : Word (k + 1)} (hw : Fixed.Anchored w) (pw : Proper w)
    {s : Axis} (h : s ∈ axes)
    {i j : Fin (k + 1)} (hi : Turn w s.1 i) (hj : Turn w s.1 j)
    {m : ℕ} (yes : Seen (answer s i j m) w) :
    ∃ t, Fixed.Anchored t ∧ Proper t ∧ Seen m t ∧ Dual.Fits w t s.1 i j i j := by
  obtain ⟨_,_,_,l,r,_⟩ := pairs s h
  obtain ⟨ok,good⟩ := Fixed.safe_pairs hw s h hi hj
  have zero := Fixed.keep hw i j _ _ ok
  have low : Half s 0 s.1 := ⟨h,.inl ⟨rfl,rfl⟩⟩
  have high : Half s s.2.1 s.2.2 := ⟨h,.inr ⟨rfl,rfl⟩⟩
  rw [answer,seen_or,read_pass high hw.1 pw hi hj,read_pass low hw.1 pw hi hj] at yes
  rcases yes with m|m
  · exact ⟨_,Fixed.keep hw _ _ _ _ good,(onArc_proper high pw hi hj).1,m,
      Fixed.fits_by_side _ _ _ _ (Fixed.adjust_legal i j _ _ _ r)⟩
  · exact ⟨_,zero,(onArc_proper low pw hi hj).1,m,
      Fixed.fits_by_side _ _ _ _ (Fixed.adjust_legal i j _ _ _ l)⟩

def ask (s : Axis) (m : ℕ) (i : Fin (k + 1)) :=
  turn s.1 i &&& allOf k (List.finRange (k + 1)) fun j =>
    if i = j then full k else away k (turn s.1 j) ||| answer s i j m

variable {P : Word (k + 1) → Prop} {m : ℕ}

theorem ask_sound (prior : Sound P m) (w : Word (k + 1)) (hw : Fixed.Anchored w)
    (ok : Proper w)
    {s : Axis} (h : s ∈ axes) {i : Fin (k + 1)} (yes : Seen (ask s m i) w) : Reaches P w := by
  have nz := (pairs s h).1
  rw [ask,seen_and,seen_turn w hw ok _ nz,seen_all] at yes
  intro W finite H z disk p hp read
  obtain ⟨j,ne,y,b⟩ := disk p s.1 i (read.symm ▸ yes.1)
  have pick := yes.2 j (List.mem_finRange _)
  rw [ite_eq_right ne.symm,seen_or,seen_away,seen_turn w hw ok _ nz] at pick
  have at_j : Turn w s.1 j := read ▸ y
  obtain ⟨t,zero,pt,mem,fits⟩ := answer_sound hw ok h yes.1 at_j
    (pick.resolve_left (not_not.mpr at_j))
  obtain ⟨q,r,e⟩ := Dual.realize (t := t) hp nz b b (read.symm ▸ fits)
  obtain ⟨u,path,done⟩ := prior t zero pt mem disk q (Vertex.route_proper hp r) e
  exact ⟨u,r.trans path,done⟩

def request (k : ℕ) [NeZero k] (m j : ℕ) := m ||| ask (Fixed.axisAt (j / (k + 1))) m
  (⟨j % (k + 1),Nat.mod_lt j (by omega)⟩ : Fin (k + 1))

def sweep (k m : ℕ) [NeZero k] (l : List ℕ) := l.foldl (request k) m

theorem sweep_sound (l : List ℕ) (prior : Sound P m) : Sound P (sweep k m l) := by
  induction l generalizing m with
  | nil => exact prior
  | cons j l ih =>
    rw [sweep,List.foldl_cons]
    apply ih
    intro w hw ok h
    rw [request,seen_or] at h
    rcases h with yes|yes
    · exact prior w hw ok yes
    exact ask_sound prior w hw ok (Fixed.axis_mem _) yes

end Ternary.SingleSide
end
end FourColor.Augment.Local.Port.Wheel.Parallel
