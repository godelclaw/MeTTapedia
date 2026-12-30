import MettapediaFourColor.HexTurnOutsideConnected

/-!
# Recovering both systems of sites from the connected sphere
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {D : V → Prop} {l : V → F2}

variable (p : Panels G D) (s : Level G D l)

theorem Panels.neighbour {i : Face G D} {t : Fin 3} {v : V}
    (a : G.Adj (p.mark i t) v) (off : ¬ D v) :
    (∃ k, p.one i k = v) ∨ ∃ k, p.two i k = v := by
  let h := p.read i t
  rcases (h.first.rim _).mp a with rfl|rfl|e|e|e
  · exact (off h.second.inside).elim
  · exact (off h.third.inside).elim
  · exact .inl ⟨_,e.symm⟩
  · exact .inr ⟨_,e.symm⟩
  exact .inr ⟨_,e.symm⟩

def Names (p : Panels G D) {z : F2}
    (a : Face G D → Fin 3 → Colour D l z) :=
  ∀ ⦃i t v⦄, G.Adj (p.mark i t) (v : Colour D l z).val → ∃ k, a i k = v

theorem Panels.names :
    Names p (p.chart s).first ∧ Names p (p.chart s).second := by
  constructor
  · intro i t v adj
    obtain ⟨k,e⟩|⟨k,e⟩ := p.neighbour adj v.property.1
    · have value : l (p.one i k) = 0 := (congrArg _ e).trans v.property.2
      have dir := ((p.primary s i k).2.2.resolve_right
        (fun m => zero_ne_one (α := F2) (value.symm.trans m.2.1))).1
      exact ⟨k,Subtype.ext (by simpa only [Panels.chart,dir,ite_true] using e)⟩
    have value : l (p.two i k) = 0 := (congrArg _ e).trans v.property.2
    have dir := ((p.primary s i k).2.2.resolve_left
      (fun m => zero_ne_one (α := F2) (value.symm.trans m.2.2))).1
    exact ⟨k,Subtype.ext (by simpa only [Panels.chart,dir,Bool.false_eq_true,ite_false] using e)⟩
  intro i t v adj
  obtain ⟨k,e⟩|⟨k,e⟩ := p.neighbour adj v.property.1
  · have value : l (p.one i k) = 1 := (congrArg _ e).trans v.property.2
    have dir := ((p.primary s i k).2.2.resolve_left
      (fun m => zero_ne_one (α := F2) (m.2.1.symm.trans value))).1
    exact ⟨k,Subtype.ext (by simpa only [Panels.chart,dir,Bool.false_eq_true,ite_false] using e)⟩
  have value : l (p.two i k) = 1 := (congrArg _ e).trans v.property.2
  have dir := ((p.primary s i k).2.2.resolve_right
    (fun m => zero_ne_one (α := F2) (m.2.2.symm.trans value))).1
  exact ⟨k,Subtype.ext (by simpa only [Panels.chart,dir,ite_true] using e)⟩

theorem rotates {I A : Type} {a : I → Fin 3 → A} {P : A → Prop}
    (go : ∀ i t, P (a i t) → P (a i (step t))) (i r) (h : P (a i r)) :
    ∀ q, P (a i q) := by
  intro q
  rcases (by decide : ∀ r q, q = r ∨ q = step r ∨ q = step (step r)) r q with h'|h'|h'
  · exact h'.symm ▸ h
  · exact h'.symm ▸ go i _ h
  exact h'.symm ▸ go i _ (go i _ h)

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (rot : SimpleGraphDartRotation.Data G) (sph : SphericalSixStarSupply.Sphere G rot)

include s sph in
theorem Panels.tied {z : F2} {a : Face G D → Fin 3 → Colour D l z} (labels : Names p a) :
    Tied a := by
  intro M go u v mu
  let skip (x : V) := ¬ D x ∧ l x ≠ z
  have diff {x y : V} (e : G.Adj x y) (x' : ¬ D x) (y' : ¬ D y) : l x ≠ l y :=
    (f2_add_eq_one_iff_ne _ _).mp ((s e).trans (tick_out x' y'))
  have ind : ∀ ⦃x y⦄, G.Adj x y → skip x → ¬ skip y := by
    intro x y e k m
    exact diff e k.1 m.1 ((by decide : ∀ a b t : F2, a ≠ t → b ≠ t → a = b)
      _ _ _ k.2 m.2)
  let live (x : V) :=
    (∀ i : Face G D, group G D x = i.val → ∀ r, M (a i r)) ∧
    ∀ w : Colour D l z, w.val = x → M w
  have inside {i : Face G D} {r : Fin 3} (m : ∀ r, M (a i r)) : live (p.mark i r) := by
    constructor
    · intro j f
      have same : i = j := Subtype.ext ((p.set i r).symm.trans f)
      exact same ▸ m
    intro w e
    exact (w.property.1 (e.symm ▸ p.marked i r)).elim
  have outside {x : V} (q : ¬ D x) (t : l x = z)
      (m : M ⟨x,q,t⟩) : live x := by
    constructor
    · rintro ⟨_,y,d,rfl⟩ f
      change group G D x = group G D y at f
      have h : x ∈ group G D y := by rw [← f]; exact .inl rfl
      exact (q (h.elim (fun e => e.symm ▸ d) And.right)).elim
    intro w h
    exact (show w = ⟨x,q,t⟩ from Subtype.ext h).symm ▸ m
  have spread : ∀ ⦃x y⦄, G.Adj x y → ¬ skip x → ¬ skip y → live x → live y := by
    intro x y e bx by' h
    by_cases dx : D x
    · obtain ⟨i,r,rfl⟩ := p.position x dx
      have m := h.1 i (p.set i r)
      by_cases dy : D y
      · have d : y ∈ group G D (p.mark i 0) := by
          rw [p.set i 0,← p.set i r]
          exact .inr ⟨e,dy⟩
        rw [(p.read i 0).group] at d
        rcases (show y = p.mark i 0 ∨ y = p.mark i 1 ∨ y = p.mark i 2 from d)
          with rfl|rfl|rfl <;> exact inside m
      have lz : l y = z := Classical.byContradiction fun ne => by' ⟨dy,ne⟩
      obtain ⟨k,w⟩ := labels (v := ⟨y,dy,lz⟩) e
      exact outside dy lz (w ▸ m k)
    have lx : l x = z := Classical.byContradiction fun ne => bx ⟨dx,ne⟩
    have dy : D y := by
      by_contra no
      exact by' ⟨no,fun t => diff e dx no (lx.trans t.symm)⟩
    obtain ⟨i,r,rfl⟩ := p.position _ dy
    obtain ⟨k,w⟩ := labels (v := ⟨x,dx,lx⟩) e.symm
    exact inside (rotates go i k (w.symm ▸ h.2 ⟨x,dx,lx⟩ rfl))
  exact (across rot sph skip ind live spread _ _
    (fun m => m.2 u.property.2) (fun m => m.2 v.property.2)
    (outside u.property.1 u.property.2 mu)).2 v rfl

end
end FourColor.HexTurn.Net
