import MettapediaFourColor.LocalPortPipeDetour

/-!
# Every short exchange preserves equal ports

On the possible four-edge detour, the two edges meeting the
first spoke at opposite ends would have the same colour. One
of them is incident with a port of that colour, which is impossible.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {f g : Field n} {a b c d : Ink}

theorem Pair.active (t : Pair a f g) (i : Index n) (h : 0 < bit (f.get i) (g.get i)) :
    f.get i ≠ a := by
  intro e
  have b : g.get i = f.get i := (t i).elim id (fun r => r.trans (by simp [e,exchangeInk]))
  simp [bit,b] at h

theorem Fork.last_fixed (h : Fork a b c) (d0 : d ≠ 0) (u : a ≠ d) (v : b ≠ d) :
    c = d := by
  by_contra x
  exact u (h.missing d0 v x)

def Same (f : Field n) := f.pent 0 = f.pent 4 ∧ f.pent 0 = f.turn 0 ∧ f.turn 0 = f.turn 10

theorem detour (hf : Legal f) (hg : Legal g) (small : cost f g ≤ 4)
    (w : f.wire 0 = g.wire 0)
    (hit : f.pent 0 ≠ g.pent 0 ∨ f.pent 4 ≠ g.pent 4 ∨
      f.turn 0 ≠ g.turn 0 ∨ f.turn 10 ≠ g.turn 10) :
    0 < bit (f.pent 0) (g.pent 0) ∧ 0 < bit (f.link 0) (g.link 0) ∧
    0 < bit (f.turn 1) (g.turn 1) := by
  let p i := bit (f.pent i) (g.pent i)
  let r i := bit (f.link i) (g.link i)
  let t i := bit (f.turn i) (g.turn i)
  have e (i) := (hf.outer i).same (hg.outer i) (congrFun w i)
  have x : t 0 = t 1 := e 0
  have y : t 2 = t 3 := e 1
  have z : t 4 = t 5 := e 2
  have b : t 6 = t 7 := e 3
  have v : t 8 = t 9 := e 4
  have l : t 9 = t 10 := e 5
  have bound : dist f.pent g.pent + dist f.link g.link + dist f.turn g.turn ≤ 4 := by
    unfold cost at small
    omega
  have s : p 0+p 1+p 2+p 3+p 4 + (r 0+r 1+r 2+r 3) +
      (2*t 1+2*t 3+2*t 5+2*t 7+3*t 10) ≤ 4 := by
    simp only [dist,Mouth,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at bound
    change p 0+(p 1+(p 2+(p 3+p 4))) + (r 0+(r 1+(r 2+r 3))) +
      (t 0+(t 1+(t 2+(t 3+(t 4+(t 5+(t 6+(t 7+(t 8+(t 9+t 10)))))))))) ≤ 4 at bound
    rw [x,y,z,b,v,l] at bound
    clear * - bound
    omega
  have h : 0 < p 0 ∨ 0 < p 4 ∨ 0 < t 1 ∨ 0 < t 10 := by
    rw [← x]
    simpa only [p,t,Nat.pos_iff_ne_zero,ne_eq,bit_zero] using hit
  have j : t 1 ≤ t 3 + r 0 ∧ t 3 ≤ t 1 + r 0 ∧ r 0 ≤ t 1 + t 3 := by
    rw [← y]
    exact (hf.front 0).costs (hg.front 0)
  have k : t 3 ≤ t 5 + r 1 ∧ t 5 ≤ t 3 + r 1 ∧ r 1 ≤ t 3 + t 5 := by
    rw [← z]
    exact (hf.front 1).costs (hg.front 1)
  have m : t 5 ≤ t 7 + r 2 ∧ t 7 ≤ t 5 + r 2 ∧ r 2 ≤ t 5 + t 7 := by
    rw [← b]
    exact (hf.front 2).costs (hg.front 2)
  have o : t 7 ≤ t 10 + r 3 ∧ t 10 ≤ t 7 + r 3 ∧ r 3 ≤ t 7 + t 10 := by
    rw [← l,← v]
    exact (hf.front 3).costs (hg.front 3)
  obtain ⟨q,d,u,_⟩ := short_route s ((hf.inner 0).costs (hg.inner 0))
    ((hf.inner 1).costs (hg.inner 1)) ((hf.inner 2).costs (hg.inner 2))
    ((hf.inner 3).costs (hg.inner 3)) j k m o h
  exact ⟨q,d,u⟩

theorem Same.keep (s : Same f) (pos : 1 ≤ n) (hf : Legal f) (hg : Legal g)
    (small : cost f g ≤ 4) (t : Pair a f g) (ha : a ≠ 0) : Same g := by
  have k : f.pent 0 = g.pent 0 ∧ f.pent 4 = g.pent 4 ∧
      f.turn 0 = g.turn 0 ∧ f.turn 10 = g.turn 10 := by
    rcases budget pos hf hg small with w|⟨x,y⟩
    · by_contra h
      have m := detour hf hg small w (by tauto)
      have u : f.link 0 ≠ a := t.active ((labels n).link 0) m.2.1
      have l : f.pent 1 = a :=
        (hf.inner 0).last_fixed ha u (t.active ((labels n).pent 0) m.1)
      have r : f.turn 2 = a :=
        (hf.front 0).last_fixed ha u (t.active ((labels n).turn 1) m.2.2)
      have e : f.pent 0 + f.pent 1 = f.turn 1 + f.turn 2 :=
        (hf.inner 0).eq.symm.trans (hf.front 0).eq
      rw [l,r,s.2.1] at e
      have b : f.wire 0 0 = f.turn 0 + f.turn 1 := (hf.outer 0).eq
      rw [add_right_cancel e,ink_twice] at b
      exact (hf.outer 0).live b
    exact ⟨congrFun x _,congrFun x _,congrFun y _,congrFun y _⟩
  unfold Same
  rw [← k.1,← k.2.1,← k.2.2.1,← k.2.2.2]
  exact s

end
end FourColor.Augment.Local.Port.Pipe
