import MettapediaFourColor.LocalPortTernaryAnswer

/-!
# Lifting a list of gap requests to actual exchanges
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Ternary

def ask (s : Axis) (m : ℕ) (i : Fin (k + 1)) :=
  turn s.1 i &&& allOf k (List.finRange (k + 1)) fun j =>
    if i = j then full k else away k (turn s.1 j) ||| answer s i j m

def Sound (P : Word (k + 1) → Prop) (m : ℕ) :=
  ∀ w, Fixed.Anchored w → Proper w → Seen m w → Reaches P w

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

def request (k : ℕ) [NeZero k] (m j : ℕ) := m ||| ask (Fixed.axisAt (j / (k+1))) m
  (⟨j % (k+1),Nat.mod_lt j (by omega)⟩ : Fin (k+1))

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

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
