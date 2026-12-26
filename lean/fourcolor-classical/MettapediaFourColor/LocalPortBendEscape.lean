import MettapediaFourColor.LocalPortBendMove

/-!
# Neither triple can remain forced

On the side gaining k, three routes would need three ports at k,
but there are only two. On the other side, forcing the same two
inequalities before and after the bend would give a single phase
difference on all three terminals. Transport it back to k and u.
Their colours agreed in c but disagree in the retained layer.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

variable {x y k w s t : W} {a : Bool} {d : W → F2} {r : Fin 3 → W}

variable {u m o l : W}

variable (g : Corner H z x y k s u m o w t l)
  (h : Swap H z a b c x y) (f : Colours a b c k s u m o w t)

include g h f in
theorem two (disk : Divides H z) :
    ¬ Span H (move a b x k) (ends z a) := by
  intro full
  have split := apart disk h.after
  rw [Bool.not_not] at split
  have tag (i) : move a b x k (ends z a i) = move a b x k k ∧
      c (ends z a i) = move a b x k k := by
    rw [read (rim g h),read h.after.2.1]
    simp [move]
  have low {i} (ne : i ≠ k) (e : move a b x k i = move a b x k k) :
      i ≠ x ∧ b i = code a := by
    have ix : i ≠ x := by
      intro r
      rw [r] at e
      exact distinct a (by simpa [move,g.xk.ne] using e.symm)
    exact ⟨ix,by simpa [move,ix,ne] using e⟩
  have stay (i) (e : move a b x k i = move a b x k k) (ne : i ≠ k) :
      c i = move a b x k k := by
    obtain ⟨ix,v⟩ := low ne e
    simpa [move] using away h ix v
  have ports (i) (edge : H.Adj k i) (e : move a b x k i = move a b x k k) :
      ∃ j : Fin 2, ![s,t] j = i := by
    obtain ⟨ix,v⟩ := low edge.ne.symm e
    rcases g.atK _ edge with rfl|rfl|rfl|rfl|rfl
    · exact (ix rfl).elim
    · exact (distinct a (v.symm.trans h.by')).elim
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    exact (distinct a ((away h ix v).symm.trans (far g h f disk))).elim
  obtain ⟨_,inj,_⟩ := assign full split tag stay ![s,t] ports
  have := Fintype.card_le_of_injective _ inj
  simp at this

private theorem twin (a b c : Ink) (d : Ink) (e : Ink)
    (ne : a ≠ b) (other : d ≠ e)
    (s : bit (ink 2) a = bit (ink 2) b) (t : bit (ink 2) d = bit (ink 2) e)
    (k : a + d = c) : b + e = c := by
  subst c
  exact (show ∀ a b d e : Ink, a ≠ b → d ≠ e →
    bit (ink 2) a = bit (ink 2) b → bit (ink 2) d = bit (ink 2) e →
      b + e = a + d by decide +kernel) _ _ _ _ ne other s t

theorem fixed {v : W → Ink} (side : Side H z a b) (next : Side H z a d)
    (hp : Lift H b p) (hv : Lift H d v) (i : Fin 3) :
    p (ends z a i) + v (ends z a i) = p (ends z a 0) + v (ends z a 0) := by
  by_cases ne : i = 0
  · rw [ne]
  apply twin _ _ _ _ _ (root side _ ne _ hp) (root next _ ne _ hv)
  · rw [hp.2,hp.2,read side.2.1,read side.2.1]
  · rw [hv.2,hv.2,read next.2.1,read next.2.1]
  rfl

include g h f in
theorem reverse_block (disk : Divides H z) (hp : Lift H b p) (hq : Lift H c q)
    (uy : p u = p y) (hv : Lift H (move a b x k) (join a b x k s p q)) :
    ¬ Side H z (!a) (move a b x k) := by
  intro no
  have routes := (outgoing g h f disk).route
  have same (i : Fin 3) :
      q (![k,u,o] i) + p (![k,u,o] i) = q (ends z (!a) 0) + p (ends z (!a) 0) := by
    obtain ⟨j,path⟩ := routes i
    have eq := fixed h.after no hq hv j
    rw [retained g h,retained g h] at eq
    exact (phase hq hp path).symm.trans eq
  have diff : q k + p k = q u + p u := (same 0).trans (same 1).symm
  have qeq : q k = q u := by
    have e : (graph H c).Adj x k := ⟨g.xk,h.cx.trans f.k2.symm⟩
    have r : (graph H c).Adj x u := ⟨g.xu,h.cx.trans f.u2.symm⟩
    rw [← underlying hq] at e r
    exact add_left_cancel (e.2.trans r.2.symm)
  rw [qeq,uy] at diff
  exact hp.1 g.ky (add_left_cancel diff)

include g h in
theorem escape (disk : Divides H z) (start : b k = code (!a)) :
    Wins H z (move a b x k) := by
  have lab := g.colours h start
  obtain ⟨p,q,hp,hq,uy,oy,st⟩ := sync g h lab disk
  have hv := assemble g h lab disk hp hq uy oy st
  have viable : Viable H (move a b x k) := ⟨_,hv⟩
  by_contra no
  have side : Side H z a (move a b x k) ∨ Side H z (!a) (move a b x k) := by
    have choice := (classify disk viable (rim g h)).mp no
    have alt := rim g h
    cases a <;> simp only [Side,viable,alt,true_and,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_false,ite_true] <;> tauto
  exact two g h lab disk (span (side.resolve_right (reverse_block g h lab disk hp hq uy hv)))

include g h in
theorem repair (disk : Divides H z) :
    Wins H z (move a b x k) ∨ Wins H z (move (!a) c x k) := by
  rcases bits a (b k) with e | e
  · right
    apply escape g h.rev disk
    rw [Bool.not_not,← h.same _ g.xk g.ky.ne,e]
  exact .inl (escape g h disk e)


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
