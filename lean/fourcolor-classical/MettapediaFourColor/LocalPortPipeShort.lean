import MettapediaFourColor.LocalPortPipeDiagonal

/-!
# The five-edge exit after the diagonal circuit

Force the change from the pentagon. The first changed arm determines
the fourth spoke. That spoke and the unchanged edges determine the
last three edges of the 11-cycle.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {f g h : Field n} {a b c d e k : Ink}

theorem Fork.force (x : Fork a b c) (y : Fork d e k) (p : a = d) (q : b = e) :
    c = k := add_left_cancel (x.eq.symm.trans (p.trans (by rw [y.eq,q])))

theorem Part.agree (p : Part f g h) (i : Index n) (e : f.get i = g.get i) :
    h.get i = g.get i := (p i).elim (fun b => b.trans e) id

def short (n : ℕ) : Field n :=
  { slant n with
    pent := fun i => if i = 4 then red else paint i
    link := fun i => if i = 3 then blue else red
    turn := fun i => if i = 8 ∨ i = 10 then red else if i = 9 then blue else paint i }

theorem short_legal (n : ℕ) : Legal (short n) := by
  have t := slant_legal n
  exact ⟨by simp only [short]; decide +kernel,
    by simp only [short]; decide +kernel,
    by simp only [short,slant,Fin.val_zero]; decide +kernel,
    t.down,t.up,t.cap⟩

theorem short_pair (n : ℕ) : Pair purple (slant n) (short n) := by
  rintro (i|i|i|⟨j,i⟩|⟨j,i⟩|⟨j,i⟩|i)
  all_goals first
    | exact .inl rfl
    | simp only [Rows.get,Sum.elim_inl,Sum.elim_inr,short,slant]; revert i; decide +kernel

theorem short_cost (n : ℕ) : cost (slant n) (short n) = 5 := by
  have z {I : Type} [Fintype I] (v : I → Ink) : dist v v = 0 := by simp [dist,bit]
  rw [cost]
  simp only [short,z,Finset.sum_const_zero,add_zero]
  simp only [slant]
  decide +kernel

theorem forced_short (hh : Legal h) (p : Part (slant n) (short n) h)
    (u : (slant n).pent 4 ≠ h.pent 4) : h = short n := by
  have g := short_legal n
  have x : h.pent 4 = (short n).pent 4 := (p (.inl 4)).resolve_left (Ne.symm u)
  have y : h.pent 3 = (short n).pent 3 := p.agree (.inl 3) rfl
  have b : h.link 3 = (short n).link 3 := by
    calc
      _ = h.pent 3 + h.pent 4 := (hh.inner 3).eq
      _ = _ := by rw [x,y]; exact (g.inner 3).eq.symm
  have w (i) : h.wire 0 i = (short n).wire 0 i :=
    p.agree (.inr (.inr (.inr (.inl (0,i))))) rfl
  have t : h.turn 7 = (short n).turn 7 := p.agree (.inr (.inr (.inl 7))) rfl
  have r : h.turn 8 = (short n).turn 8 := (hh.front 3).force (g.front 3) b t
  have s : h.turn 9 = (short n).turn 9 := (hh.outer 4).force (g.outer 4) (w 4) r
  have l : h.turn 10 = (short n).turn 10 := (hh.outer 5).force (g.outer 5) (w 5) s
  apply Rows.ext_get
  rintro (i|i|i|m|m|m|m)
  · fin_cases i <;> first | exact x | exact p.agree _ rfl
  · fin_cases i <;> first | exact b | exact p.agree _ rfl
  · fin_cases i <;> first | exact r | exact s | exact l | exact p.agree _ rfl
  all_goals exact p.agree _ rfl

theorem short_exit (n : ℕ) : Atom purple (slant n) (short n) ∧ Exit (short n) := by
  refine ⟨⟨by decide,slant_legal n,short_legal n,short_pair n,.inl 4,?_,
    fun _ => forced_short⟩, (short_legal n).exit ?_⟩
  · change blue ≠ red
    decide
  change blue ≠ red
  decide

end
end FourColor.Augment.Local.Port.Pipe
