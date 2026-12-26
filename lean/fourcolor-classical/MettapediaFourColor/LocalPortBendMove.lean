import MettapediaFourColor.LocalPortBendSync

/-!
# Move the change from y to k

Starting at b, change the low bit at x and k only. At x take
the old colour of k. At k take the partner of the common colour
of s and t. On the other vertices use the two synchronised
colourings, one on each layer. No exterior boundary is frozen.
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

def move (a : Bool) (b : W → F2) (x k : W) (i : W) : F2 :=
  if i = k then code a else if i = x then code (!a) else b i

def join (a : Bool) (b : W → F2) (x k s : W) (p q : W → Ink) (i : W) : Ink :=
  if i = k then q s + ink 2 else if i = x then p k else
    if b i = code a then q i else p i

variable (g : Corner H z x y k s u m o w t l)
  (h : Swap H z a b c x y) (f : Colours a b c k s u m o w t)

include h in
theorem away (e : i ≠ x) (t : b i = code a) : c i = code a := by
  exact h.stay i e t

include h in
theorem offX : x ∉ Set.range z := by
  rintro ⟨i,rfl⟩
  exact distinct a (h.bx.symm.trans
    ((same_rim h.before.2.1 h.after.2.1 i).trans h.cx))

include g h in
theorem outside (i : Fin 6) : move a b x k (z i) = b (z i) := by
  have e : z i ≠ x := fun e => offX h ⟨i,e⟩
  have l : z i ≠ k := fun l => g.off ⟨i,l⟩
  simp [move,e,l]

include g h in
theorem rim : Alternates z (move a b x k) := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅⟩ := h.before.2.1
  exact ⟨(outside g h 0).trans a₀,(outside g h 1).trans a₁,
    (outside g h 2).trans a₂,(outside g h 3).trans a₃,
    (outside g h 4).trans a₄,(outside g h 5).trans a₅⟩

include g h in
theorem retained (p q : W → Ink) (i : Fin 3) :
    join a b x k s p q (ends z (!a) i) = p (ends z (!a) i) := by
  have e : ends z (!a) i ≠ x := fun e => offX h ⟨_,e⟩
  have l : ends z (!a) i ≠ k := fun l => g.off ⟨_,l⟩
  have ne : b (ends z (!a) i) ≠ code a :=
    fun r => distinct a (r.symm.trans (read h.before.2.1 _ _))
  simp only [join,ite_eq_right l,ite_eq_right e,ite_eq_right ne]

include h f in
theorem tag (hp : Lift H b p) (hq : Lift H c q) (i : W) :
    bit (ink 2) (join a b x k s p q i) = move a b x k i := by
  unfold join move
  split
  · rw [same_bit,hq.2,f.s2]
  split
  · rw [hp.2,f.k1]
  split
  · next _ ne e => rw [hq.2,away h ne e,e]
  exact hp.2 _

include g h f in
theorem assemble (disk : Divides H z) (hp : Lift H b p) (hq : Lift H c q)
    (uy : p u = p y) (oy : p o = p y) (st : q s = q t) :
    Lift H (move a b x k) (join a b x k s p q) := by
  let v := join a b x k s p q
  have atX : v x = p k := by simp [v,join,g.xk.ne]
  have atK : v k = q s + ink 2 := by simp [v,join]
  have common {i j} (eq : v i = v j) : move a b x k i = move a b x k j :=
    (tag h f hp hq _).symm.trans ((congrArg _ eq).trans (tag h f hp hq _))
  have fromK (i) (edge : H.Adj k i) (eq : v k = v i) : False := by
    have ne := edge.ne.symm
    have ix : i ≠ x := by
      intro e
      have m := common eq
      rw [e] at m
      exact distinct a (by simpa [move,g.xk.ne] using m)
    have low : b i = code a := by simpa [move,ix,ne] using (common eq).symm
    have identical : q i = q s := by
      rcases g.atK _ edge with rfl|rfl|rfl|rfl|rfl
      · exact (ix rfl).elim
      · exact (distinct a (low.symm.trans h.by')).elim
      · rfl
      · exact st.symm
      exact (distinct a ((away h ix low).symm.trans (far g h f disk))).elim
    rw [atK] at eq
    have bad : q s + ink 2 = q s := by simpa [v,join,ne,ix,low,identical] using eq
    exact (show ∀ u : Ink, u + ink 2 ≠ u by decide +kernel) _ bad
  have fromX (i) (edge : H.Adj x i) (eq : v x = v i) : False := by
    have ne := edge.ne.symm
    have ik : i ≠ k := fun e => fromK _ (e ▸ edge.symm) (e ▸ eq.symm)
    have low : b i = code (!a) := by simpa [move,g.xk.ne,ne,ik] using (common eq).symm
    have identical : p i = p y := by
      rcases g.atX _ edge with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rfl
      · exact (ik rfl).elim
      · exact (distinct a (f.s1.symm.trans low)).elim
      · exact uy
      · exact (distinct a (f.m1.symm.trans low)).elim
      · exact oy
      exact (distinct a (f.w1.symm.trans low)).elim
    rw [atX] at eq
    exact hp.1 g.ky (by simpa [v,join,ik,ne,low,(distinct a).symm,identical] using eq)
  refine ⟨fun i j e eq => ?_,tag h f hp hq⟩
  change v i = v j at eq
  by_cases ik : i = k
  · subst i; exact fromK _ e eq
  by_cases jk : j = k
  · subst j; exact fromK _ e.symm eq.symm
  by_cases ix : i = x
  · subst i; exact fromX _ e eq
  by_cases jx : j = x
  · subst j; exact fromX _ e.symm eq.symm
  have low : b i = b j := by simpa [move,ik,jk,ix,jx] using common eq
  simp only [v,join,ite_eq_right ik,ite_eq_right jk,ite_eq_right ix,ite_eq_right jx,low] at eq
  split at eq
  · exact hq.1 e eq
  exact hp.1 e eq


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
