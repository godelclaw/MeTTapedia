import MettapediaFourColor.LocalPortPrismCross

/-!
# Equalize two edge differences or transpose them

Use their sum as the change and request the first edge. It takes
the old value of the second. If the second also changes it must
be the return edge, so every other edge stays unchanged.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}
variable [Finite W]

theorem switch (disk : PlanarCuts H z) (rim : Rim H z) (ok : Vertex.Proper H p)
    (diff : gap z p i ≠ gap z p j) :
    ∃ q, Rounds H 1 p q ∧ (gap z q i = gap z q j ∨
      gap z q = gap z p ∘ Equiv.swap i j) := by
  let v := gap z p
  let k := v i + v j
  have nz : k ≠ 0 := (show ∀ x y : Ink, x ≠ y → x+y ≠ 0 by decide +kernel) _ _ diff
  have at_i : v i ≠ k := (show ∀ x y : Ink, y ≠ 0 → x ≠ x+y by decide +kernel)
    _ _ (nonzero rim ok j)
  obtain ⟨m,read,_⟩ := disk.read (p := p) (a := k)
  obtain ⟨q,path,h⟩ := request disk ok nz read (turn rim ok nz at_i)
  have to_j : v i + k = v j :=
    (show ∀ x y : Ink, x+(x+y) = y by decide +kernel) _ _
  have to_i : v j + k = v i :=
    (show ∀ x y : Ink, y+(x+y) = x by decide +kernel) _ _
  refine ⟨q,path,?_⟩
  rw [h]
  change togglePair v k i (m i) i = togglePair v k i (m i) j ∨
    togglePair v k i (m i) = v ∘ Equiv.swap i j
  by_cases back : m i = j
  · right
    rw [back]
    funext l
    by_cases li : l = i
    · subst l; simpa [togglePair] using to_j
    by_cases lj : l = j
    · subst l; simpa [togglePair] using to_i
    simp [togglePair,li,lj,Equiv.swap_apply_of_ne_of_ne li lj]
  have ji : j ≠ i := fun e => diff (by rw [e])
  left
  simpa [togglePair,ji,Ne.symm back] using to_j

/-- Two gaps that differ in every field of a single Kempe orbit. -/
def Separate (H : SimpleGraph W) (z : Fin n → W) (p : W → Ink) (i j : Fin n) :=
  ∀ q, Vertex.Route H p q → gap z q i ≠ gap z q j

omit [Finite W] in
theorem Separate.symm (ij : Separate H z p i j) : Separate H z p j i :=
  fun q route => (ij q route).symm

theorem Separate.permute (ij : Separate H z p i j) (disk : PlanarCuts H z)
    (rim : Rim H z) (ok : Vertex.Proper H p) (reach : Vertex.Route H p q) :
    ∃ r, Rounds H 1 q r ∧ gap z r = gap z q ∘ Equiv.swap i j := by
  obtain ⟨r,path,e⟩ := switch disk rim (Vertex.route_proper ok reach) (ij q reach)
  exact ⟨r,path,e.resolve_left (ij r (reach.trans path.route))⟩

/-- Permanent inequality classes are cliques after adding the diagonal. -/
theorem Separate.close (ij : Separate H z p i j) (id : Separate H z p i d)
    (disk : PlanarCuts H z) (rim : Rim H z) (ok : Vertex.Proper H p) (jd : j ≠ d) :
    Separate H z p j d := by
  have di : d ≠ i := fun e => id _ .refl (by rw [e])
  intro q reach
  obtain ⟨r,path,v⟩ := ij.permute disk rim ok reach
  have diff := id _ (reach.trans path.route)
  simpa only [v,Function.comp_apply,Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne di jd.symm] using diff

theorem Separate.no_four (ij : Separate H z p i j) (id : Separate H z p i d)
    (ie : Separate H z p i e) (disk : PlanarCuts H z) (rim : Rim H z)
    (ok : Vertex.Proper H p) (jd : j ≠ d) (je : j ≠ e) : d = e := by
  by_contra de
  exact (show ∀ x y u v : Ink, x ≠ 0 → y ≠ 0 → u ≠ 0 → v ≠ 0 →
    x ≠ y → x ≠ u → x ≠ v → y ≠ u → y ≠ v → u ≠ v → False by decide +kernel)
    _ _ _ _ (nonzero rim ok i) (nonzero rim ok j) (nonzero rim ok d)
    (nonzero rim ok e) (ij _ .refl) (id _ .refl) (ie _ .refl)
    (ij.close id disk rim ok jd _ .refl) (ij.close ie disk rim ok je _ .refl)
    (id.close ie disk rim ok de _ .refl)

end
end FourColor.Augment.Local.Port.Dual.Prism
