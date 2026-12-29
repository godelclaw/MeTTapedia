import MettapediaFourColor.LocalPortJoint

/-!
# An interval cut by two visits of one component

Give an arbitrary connected part of the exterior one bit and its
complement the other. Between two visits of this part, a component
of the complement cannot get out. We will apply this to two-colour
components, which need not have interval traces on the rim.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}
  {n : ℕ} [NeZero n] {z : Fin n → W} {i j s t : Fin n}

omit [NeZero n] in
private theorem fixed {b : W → F2} (sub : J ≤ H) {a : Ink}
    (same : ∀ ⦃x y⦄, J.Adj x y → p x = p y)
    (flat : ∀ ⦃x y⦄, H.Adj x y → bit a (p x) = bit a (p y) → b x = b y)
    {x y : W} (w : J.Reachable x y) : b x = b y := by
  rw [reachable_iff_reflTransGen] at w
  induction w with
  | refl => rfl
  | tail _ e ih => exact ih.trans (flat (sub e) (congrArg _ (same e)))

private theorem through_aux (disk : Divides H z) (sub : J ≤ H)
    (chord : J.Reachable (z i) (z j)) (off : ¬J.Reachable (z i) (z s))
    (chain : J.Reachable (z s) (z t)) (l : i < s) (r : s < j) : i < t ∧ t < j := by
  classical
  let K := J.Reachable (z i)
  let c (v : W) : Ink := if K v then (1,0) else (0,0)
  have same {x y : W} (e : J.Adj x y) : c x = c y := by
    have h : K x ↔ K y :=
      ⟨fun g => g.trans e.reachable, fun g => g.trans e.symm.reachable⟩
    simp only [c,h]
  let S := Finset.univ.filter (fun v => v < s ∧ K (z v))
  have mi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,.rfl⟩
  let k := S.max' ⟨i,mi⟩
  have ik : i ≤ k := Finset.le_max' _ _ mi
  have ⟨ks,linkK⟩ := (Finset.mem_filter.mp (show k ∈ S from Finset.max'_mem _ _)).2
  have clear (v : Fin n) (kv : k < v) (vs : v ≤ s) : c (z v) = (0,0) := by
    refine ite_eq_right (fun h => ?_)
    rcases vs.eq_or_lt with e|e
    · exact off (e ▸ h)
    exact kv.not_ge (Finset.le_max' _ _ (show v ∈ S from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,h⟩))
  have next (v : Fin n) (vs : v < s) : v < v+1 ∧ v+1 ≤ s := by
    have := Fin.val_add_one_of_lt' (i := v) (by omega)
    omega
  have turn : Turn (c ∘ z) (0,1) k := by
    change bit (0,1) (c (z k)) ≠ bit (0,1) (c (z (k+1)))
    rw [show c (z k) = (1,0) from ite_eq_left linkK, clear _ (next k ks).1 (next k ks).2]
    decide +kernel
  obtain ⟨v,ne,h,b,flat,read⟩ := disk c (0,1) k turn
  have keep {x y : Fin n} (w : J.Reachable (z x) (z y)) :
      between k v x ↔ between k v y := by
    rw [← read,← read,fixed sub (fun _ _ e => same e) flat w]
  have no := keep (linkK.symm.trans chord)
  unfold between at no
  have kv : k < v := by omega
  have vj : v < j := by omega
  have sv : s ≤ v := by
    by_contra! vs
    apply h
    rw [Function.comp_apply,Function.comp_apply,clear v kv vs.le,
      clear _ (kv.trans (next v vs).1) (next v vs).2]
  have side := keep chain
  unfold between at side
  omega

theorem Divides.through (disk : Divides H z) (sub : J ≤ H)
    (chord : J.Reachable (z i) (z j)) (off : ¬J.Reachable (z i) (z s))
    (chain : J.Reachable (z s) (z t)) (mid : between i j s) : between i j t := by
  rcases mid with ⟨l,r⟩|⟨l,r⟩
  · have ⟨a,b⟩ := through_aux disk sub chord off chain l
      (r.lt_of_ne (by rintro rfl; exact off chord))
    exact Or.inl ⟨a,b.le⟩
  · have ⟨a,b⟩ := through_aux disk sub chord.symm (fun h => off (chord.trans h))
      chain l (r.lt_of_ne (by rintro rfl; exact off .rfl))
    exact Or.inr ⟨a,b.le⟩

end
end FourColor.Augment.Local.Port.Dual
