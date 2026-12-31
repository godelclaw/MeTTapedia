import MettapediaFourColor.LocalPortPrism

/-!
# Breaking a pair of crossed equalities

The five gaps may lie anywhere. If the last three omit a nonzero
difference, use that difference for the round. The omission persists.
Keeping both equalities would force two interlacing returns in one
and the same planar matching.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}

structure Frame (b c d e f : Fin n) : Prop where
  bc : b ≠ c
  bd : b ≠ d
  be : b ≠ e
  bf : b ≠ f
  cd : c ≠ d
  ce : c ≠ e
  cf : c ≠ f
  cross : ¬ (between b e c ↔ between b e f)

abbrev Three (x y z : Ink) := x ≠ y ∧ x ≠ z ∧ y ≠ z

abbrev Rainbow (v : Fin n → Ink) (d e f : Fin n) := Three (v d) (v e) (v f)

abbrev Same (v : Fin n → Ink) (b c e f : Fin n) := v b = v e ∧ v c = v f

/-- Two possible types of exit. -/
def Out (v : Fin n → Ink) (b c d e f : Fin n) :=
  if Rainbow v d e f then v b = v c ∨ Same v b c e f else ¬ Same v b c e f

theorem absent (x y u : Ink) (h : ¬Three x y u) :
    ∃ a : Ink, a ≠ 0 ∧ x ≠ a ∧ y ≠ a ∧ u ≠ a :=
  (show ∀ x y u : Ink, ¬Three x y u → ∃ a : Ink, a ≠ 0 ∧ x ≠ a ∧ y ≠ a ∧ u ≠ a
    by decide +kernel) x y u h

omit [NeZero n] in
theorem still_absent {v : Fin n → Ink} (h : v d ≠ a) (nz : v d ≠ 0) :
    togglePair v a i j d ≠ a := by
  unfold togglePair
  split
  · exact (show ∀ x y : Ink, x ≠ 0 → x+y ≠ y by decide +kernel) _ _ nz
  exact h

omit [NeZero n] in
theorem mate {v : Fin n → Ink} (nz : a ≠ 0) (diff : b ≠ e)
    (start : v b = v e) (last : togglePair v a b j b = togglePair v a b j e) : j = e := by
  by_contra bad
  simp only [togglePair, true_or, ↓reduceIte, diff.symm, Ne.symm bad, or_self, start] at last
  exact (show ∀ x k : Ink, k ≠ 0 → x+k ≠ x by decide +kernel) _ _ nz last

variable [Finite W]

theorem break_cross (disk : PlanarCuts H z) (rim : Rim H z) (ok : Vertex.Proper H p)
    (fr : Frame b c d e f) (few : ¬ Rainbow (gap z p) d e f) :
    ∃ q, Rounds H 1 p q ∧ Out (gap z q) b c d e f := by
  by_cases same : Same (gap z p) b c e f
  · obtain ⟨k,nz,dk,ek,fk⟩ := absent _ _ _ few
    obtain ⟨m,read,_⟩ := disk.read (p := p) (a := k)
    have tb := turn rim ok nz (same.1.symm ▸ ek : gap z p b ≠ k)
    have tc := turn rim ok nz (same.2.symm ▸ fk : gap z p c ≠ k)
    by_contra! no
    have preserves (i : Fin n) (at_i : Turn (p ∘ z) k i) :
        Same (togglePair (gap z p) k i (m i)) b c e f := by
      obtain ⟨q,round,edge⟩ := request disk ok nz read at_i
      have new := nonzero rim (Vertex.route_proper ok round.route)
      rw [edge] at new
      have two : ¬ Rainbow (togglePair (gap z p) k i (m i)) d e f :=
        (show ∀ a x y u : Ink, a ≠ 0 → x ≠ 0 → y ≠ 0 → u ≠ 0 →
          x ≠ a → y ≠ a → u ≠ a → ¬ Three x y u by decide +kernel)
          k _ _ _ nz (new d) (new e) (new f)
          (still_absent dk (nonzero rim ok d)) (still_absent ek (nonzero rim ok e))
          (still_absent fk (nonzero rim ok f))
      have h := no q round
      rw [edge,Out,ite_eq_right two] at h
      exact not_not.mp h
    have be := mate nz fr.be same.1 (preserves b tb).1
    have cf := mate nz fr.cf same.2 (preserves c tc).2
    have nest := read.1.nested b c ((read.1.moved b).mpr tb)
      ((read.1.moved c).mpr tc) fr.bc (by rw [be]; exact fr.ce.symm)
    rw [be,cf] at nest
    exact fr.cross nest
  exact ⟨p,.stay,by rw [Out,ite_eq_right few]; exact same⟩

end
end FourColor.Augment.Local.Port.Dual.Prism
