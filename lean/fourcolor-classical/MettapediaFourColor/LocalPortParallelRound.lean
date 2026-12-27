import MettapediaFourColor.LocalPortParallelPair

/-!
# Backward induction on complete colouring witnesses
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

def ask (s : Axis) (m : ℕ) (i : Fin k) :=
  turn s.1 i &&& allOf k (List.finRange k) fun j =>
    if i = j then full k else away k (turn s.1 j) ||| answer s i j m

def expand (k m : ℕ) [NeZero k] :=
  m ||| someOf axes (fun s => someOf (List.finRange k) (ask s m))

def grow (k m : ℕ) [NeZero k] : ℕ → ℕ
  | 0 => m
  | n+1 => expand k (grow k m n)

def Sound (P : Word k → Prop) (m : ℕ) :=
  ∀ w, w 0 = 0 → Read m w → Reaches P w

variable {P : Word k → Prop} {m : ℕ}

theorem ask_sound (prior : Sound P m) (w : Word k) (hw : w 0 = 0)
    {s : Axis} (h : s ∈ axes) {i : Fin k} (yes : Read (ask s m i) w) : Reaches P w := by
  have nz := (pairs s h).1
  rw [ask,read_and,read_turn w hw _ nz,read_all] at yes
  intro W finite H z disk p hp read
  obtain ⟨j,ne,y,b⟩ := disk p s.1 i (read.symm ▸ yes.1)
  have pick := yes.2 j (List.mem_finRange _)
  rw [ite_eq_right ne.symm,read_or,read_away,read_turn w hw _ nz] at pick
  have at_j : Turn w s.1 j := read ▸ y
  obtain ⟨t,zero,mem,fits⟩ := answer_sound hw h i j (pick.resolve_left (not_not.mpr at_j))
  obtain ⟨q,r,e⟩ := Dual.realize (t := t) hp nz b b (read.symm ▸ fits)
  obtain ⟨u,path,done⟩ := prior t zero mem disk q (Vertex.route_proper hp r) e
  exact ⟨u,r.trans path,done⟩

theorem grow_sound (prior : Sound P m) (n) : Sound P (grow k m n) := by
  induction n with
  | zero => exact prior
  | succ n ih =>
    intro w hw r
    rw [grow,expand,read_or,read_some] at r
    rcases r with r|⟨s,h,yes⟩
    · exact ih _ hw r
    obtain ⟨i,_,v⟩ := (read_some _ _ _).mp yes
    exact ask_sound ih _ hw h v

end
end FourColor.Augment.Local.Port.Wheel.Parallel
