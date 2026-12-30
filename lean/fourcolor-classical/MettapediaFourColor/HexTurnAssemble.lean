import MettapediaFourColor.HexTurnPanel

/-!
# Reconstructing all the triangles from one shared assignment
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

abbrev Paint := F2 × F2

variable {V : Type} {G : SimpleGraph V} {D : V → Prop}
  {x y z a b c i j k : V} {l t : V → F2} {p : V → Paint}

def Level (G : SimpleGraph V) (D : V → Prop) (l : V → F2) :=
  ∀ ⦃x y⦄, G.Adj x y → l x + l y = tick G D x y

def Matches (G : SimpleGraph V) (D : V → Prop) (t : V → F2) :=
  ∀ ⦃x y z a b c i j k⦄, Tile G D x y z a b c i j k → Turn (t a) (t b) (t c) (t i) (t j) (t k)

def Outside (D : V → Prop) (l t : V → F2) (p : V → Paint) :=
  ∀ w, ¬ D w → p w = (l w, t w)

def Sound (G : SimpleGraph V) (p : V → Paint) (x : V) :=
  ∀ ⦃y⦄, G.Adj x y → p x ≠ p y

def Proper (G : SimpleGraph V) (p : V → Paint) := ∀ x, Sound G p x

private theorem eq_of_sum {v w : F2} (h : v + w = 0) : v = w :=
  add_right_cancel (h.trans (zmod2_add_self _).symm)

theorem Tile.flow (h : Tile G D x y z a b c i j k) (s : Level G D l) :
    l x = l y ∧ l x ≠ l a ∧ l x = l k := by
  obtain ⟨xy,_,xa,_,xk⟩ := h.first.adj
  exact ⟨eq_of_sum ((s xy).trans h.edges.1),
    (f2_add_eq_one_iff_ne _ _).mp ((s xa).trans h.first.single),
    eq_of_sum ((s xk).trans h.edges.2.2)⟩

private theorem other {u v w : F2} (hv : u ≠ v) (hw : u ≠ w) : v = w :=
  add_left_cancel (((f2_add_eq_one_iff_ne _ _).mpr hv).trans
    ((f2_add_eq_one_iff_ne _ _).mpr hw).symm)

theorem Tile.read (h : Tile G D x y z a b c i j k)
    (s : Level G D l) (out : Outside D l t p) :
    Full (p a) (p b) (p c) (p i) (p j) (p k) ↔
      Turn (t a) (t b) (t c) (t i) (t j) (t k) := by
  obtain ⟨xy,xa,xk⟩ := h.flow s
  obtain ⟨_,yb,yi⟩ := h.next.flow s
  obtain ⟨zx,zc,zj⟩ := h.next.next.flow s
  rw [← xy] at yb yi
  rw [zx] at zc zj
  rw [out a h.first.one,out b h.second.one,out c h.third.one,
    out i h.second.south,out j h.first.north,out k h.first.south,
    ← other xa yb, ← other xa zc, ← yi, ← zj, ← xk]
  exact full_iff xa.symm

theorem Corner.sound (w : Corner G D x y z a j k)
    (xy : p x ≠ p y) (xz : p x ≠ p z)
    (fit : Fits (p x) (p a) (p j) (p k)) : Sound G p x := by
  intro u e
  rcases (w.rim u).mp e with rfl|rfl|rfl|rfl|rfl
  · exact xy
  · exact xz
  · exact fit.1
  · exact fit.2.1
  exact fit.2.2

theorem Corner.fits (w : Corner G D x y z a j k) (ok : Sound G p x) :
    Fits (p x) (p a) (p j) (p k) :=
  ⟨ok w.adj.2.2.1,ok w.adj.2.2.2.1,ok w.adj.2.2.2.2⟩

theorem Corner.isolated (h : Corner G D x y z a j k)
    {w : V} (inD : D w) (adj : G.Adj x w) : w = y ∨ w = z := by
  rcases (h.rim _).mp adj with rfl|rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact (h.one inD).elim
  · exact (h.north inD).elim
  exact (h.south inD).elim

/-- Replace all three centres at once. Other triangles keep every
edge check already obtained, even if they read the same boundary. -/
theorem Tile.apply (h : Tile G D x y z a b c i j k)
    (works : Full (p a) (p b) (p c) (p i) (p j) (p k)) :
    ∃ q, (∀ w, ¬ D w → q w = p w) ∧ Sound G q x ∧
      ∀ w, D w → Sound G p w → Sound G q w := by
  obtain ⟨u,v,w,uv,vw,wu,f,g,r⟩ := works
  let q (o : V) : Paint := if o = x then u else if o = y then v else if o = z then w else p o
  have away (o : V) (a : o ≠ x) (b : o ≠ y) (c : o ≠ z) : q o = p o := by
    simp [q,a,b,c]
  have keep (o : V) (off : ¬ D o) : q o = p o := by
    apply away <;> rintro rfl
    · exact off h.first.inside
    · exact off h.second.inside
    exact off h.third.inside
  have e : q x ≠ q y := by simpa [q,h.first.adj.1.ne.symm] using uv
  have xq : q x = u := by simp [q]
  have yq : q y = v := by simp [q,h.first.adj.1.ne.symm]
  have zq : q z = w := by simp [q,h.third.adj.1.ne,h.second.adj.1.ne.symm]
  have e' : q y ≠ q z := by rwa [yq,zq]
  have e'' : q z ≠ q x := by rwa [zq,xq]
  have fixx : Sound G q x := h.first.sound e e''.symm (by
    rwa [xq,keep _ h.first.one,keep _ h.first.north,keep _ h.first.south])
  refine ⟨q,keep,fixx,?_⟩
  intro o inside good
  by_cases a₁ : o = x
  · exact a₁.symm ▸ fixx
  by_cases a₂ : o = y
  · subst o
    exact h.second.sound e' e.symm (by
      rwa [yq,keep _ h.second.one,keep _ h.second.north,keep _ h.second.south])
  by_cases a₃ : o = z
  · subst o
    exact h.third.sound e'' e'.symm (by
      rwa [zq,keep _ h.third.one,keep _ h.third.north,keep _ h.third.south])
  intro m om
  have n : m ≠ x := fun v => (h.first.isolated inside (v ▸ om.symm)).elim a₂ a₃
  have s : m ≠ y := fun v => (h.second.isolated inside (v ▸ om.symm)).elim a₃ a₁
  have u : m ≠ z := fun v => (h.third.isolated inside (v ▸ om.symm)).elim a₁ a₂
  rw [away o a₁ a₂ a₃,away m n s u]
  exact good om

theorem partial_fill (packed : Packed G D) (s : Level G D l)
    (ok : Matches G D t) (u : Finset V) :
    ∃ p, Outside D l t p ∧ ∀ x ∈ u, D x → Sound G p x := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ⟨fun x => (l x, t x),fun _ _ => rfl,by simp⟩
  | @insert x u _ ih =>
    obtain ⟨p,hp,good⟩ := ih
    by_cases dx : D x
    · obtain ⟨y,z,a,b,c,i,j,k,h⟩ := packed _ dx
      obtain ⟨q,eq,ready,keep⟩ := h.apply ((h.read s hp).mpr (ok h))
      refine ⟨q,fun w no => (eq w no).trans (hp w no),?_⟩
      intro w hw dw
      rcases Finset.mem_insert.mp hw with rfl|mem
      · exact ready
      exact keep w dw (good w mem dw)
    refine ⟨p,hp,?_⟩
    intro w hw dw
    rcases Finset.mem_insert.mp hw with rfl|mem
    · exact (dx dw).elim
    exact good w mem dw

/-- Exact for the fixed first coordinate on the untouched graph. -/
theorem extends_iff [Finite V] (packed : Packed G D) (s : Level G D l) :
    (∃ p, Outside D l t p ∧ Proper G p) ↔ Matches G D t := by
  constructor
  · rintro ⟨p,out,proper⟩ _ _ _ _ _ _ _ _ _ h
    apply (h.read s out).mp
    exact ⟨p _,p _,p _,proper _ h.first.adj.1,proper _ h.second.adj.1,
      proper _ h.third.adj.1,h.first.fits (proper _),h.second.fits (proper _),
      h.third.fits (proper _)⟩
  intro ok
  let _ := Fintype.ofFinite V
  obtain ⟨p,hp,good⟩ := partial_fill packed s ok Finset.univ
  refine ⟨p,hp,?_⟩
  intro x y xy
  by_cases dx : D x
  · exact good x (Finset.mem_univ _) dx xy
  by_cases dy : D y
  · exact (good y (Finset.mem_univ _) dy xy.symm).symm
  have d := (f2_add_eq_one_iff_ne _ _).mp ((s xy).trans (tick_out dx dy))
  rw [hp x dx,hp y dy]
  exact fun h => d (congrArg Prod.fst h)

end
end FourColor.HexTurn
