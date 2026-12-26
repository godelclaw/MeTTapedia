import MettapediaFourColor.LocalPortBendLeaf

/-!
# Recolouring the boundary face and the crossing together

The second partition gives a common colour to the first
triple of terminals. At the old layer of the changed boundary
face, flip its entire component after synchronising the three
arms of the heptagon. The two retained colourings now give
a proper colouring even at the boundary face itself.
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
variable {v : Fin 7 → W} {j' : Fin 3}

def Spare (H : SimpleGraph W) (z : Fin 6 → W) (x y k : W) :=
  ∀ i, H.Adj k i → i ≠ x → i ≠ y → i ∈ Set.range z

abbrev merged (a : Bool) (z : Fin 6 → W) (b : W → F2) (x k : W) (p q : W → Ink) :=
  join a b x k (ends z a 0) p q

variable (h : Swap H z a b c x y) (kx : H.Adj k x) (ky : H.Adj k y)
  (old : b k = code (!a)) (hp : Lift H b p) (hq : Lift H c q)

include h old hp hq in
theorem merged_tag (i : W) :
    bit (ink 2) (merged a z b x k p q i) = move a b x k i := by
  unfold merged join move
  split
  · rw [same_bit,hq.2,read h.after.2.1]
  split
  · rw [hp.2,old]
  split
  · next _ ne e => rw [hq.2,away h ne e,e]
  exact hp.2 _

include h old in
theorem same_triple (eq : ∀ i, q (ends z a i) = q (ends z a 0)) (p : W → Ink)
    (i : Fin 3) : merged a z b x k p q (ends z a i) = q (ends z a 0) := by
  have tag := read h.before.2.1 a i
  have ik : ends z a i ≠ k :=
    fun e => distinct a (tag.symm.trans ((congrArg b e).trans old))
  have ix : ends z a i ≠ x := fun e => offX h ⟨_,e⟩
  simp only [merged,join,ite_eq_right ik,ite_eq_right ix,ite_eq_left tag,eq i]

theorem on_triple (alt : Alternates z b) (near : i ∈ Set.range z)
    (lo : b i = code a) : ∃ t, ends z a t = i := by
  obtain ⟨j,rfl⟩ := near
  obtain ⟨r,t,rfl⟩ := index_split j
  have s := (show ∀ x y, code x = code y → x = y by decide)
    r a ((read alt r t).symm.trans lo)
  exact ⟨t,by rw [← s]; rfl⟩

include h kx old hp hq in
theorem edge_check (spare : Spare H z x y k)
    (eq : ∀ i, q (ends z a i) = q (ends z a 0))
    (pins : ∀ i, H.Adj x i → i ≠ k → b i = code (!a) → p k ≠ p i) :
    Lift H (move a b x k) (merged a z b x k p q) := by
  let v := merged a z b x k p q
  have atX : v x = p k := by simp [v,merged,join,kx.ne.symm]
  have atK : v k = q (ends z a 0) + ink 2 := by simp [v,merged,join]
  have common {i j} (e : v i = v j) : move a b x k i = move a b x k j :=
    (merged_tag h old hp hq _).symm.trans ((congrArg _ e).trans (merged_tag h old hp hq _))
  have fromK (i) (edge : H.Adj k i) (e : v k = v i) : False := by
    have ix : i ≠ x := by
      intro r
      subst i
      exact distinct a (by simpa [move,kx.ne.symm] using common e)
    have low : b i = code a := by simpa [move,ix,edge.ne.symm] using (common e).symm
    have iy : i ≠ y := fun r => distinct a (low.symm.trans ((congrArg b r).trans h.by'))
    obtain ⟨t,rfl⟩ := on_triple h.before.2.1 (spare i edge ix iy) low
    have clash := atK.symm.trans (e.trans (same_triple h old eq p t))
    exact (show ∀ A : Ink, A + ink 2 ≠ A by decide +kernel) _ clash
  have fromX (i) (edge : H.Adj x i) (e : v x = v i) : False := by
    have ik : i ≠ k := fun r => fromK _ (r ▸ edge.symm) (r ▸ e.symm)
    have tag : b i = code (!a) := by
      simpa [move,kx.ne.symm,ik,edge.ne.symm] using (common e).symm
    apply pins _ edge ik tag
    simpa [v,merged,join,ik,edge.ne.symm,tag,(distinct a).symm] using atX.symm.trans e
  refine ⟨fun i j edge e => ?_,merged_tag h old hp hq⟩
  change v i = v j at e
  by_cases ik : i = k
  · subst i; exact fromK _ edge e
  by_cases jk : j = k
  · subst j; exact fromK _ edge.symm e.symm
  by_cases ix : i = x
  · subst i; exact fromX _ edge e
  by_cases jx : j = x
  · subst j; exact fromX _ edge.symm e.symm
  have tag : b i = b j := by simpa [move,ik,jk,ix,jx] using common e
  simp only [v,merged,join,ite_eq_right ik,ite_eq_right jk,ite_eq_right ix,ite_eq_right jx,tag] at e
  split at e
  · exact hq.1 edge e
  exact hp.1 edge e


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
