import MettapediaFourColor.HexTurnAssemble

/-!
# The exact two comparisons for a pair of adjacent pentagons
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {D : V → Prop}
  {x y a b c i j k : V} {p : V → Paint}

def Avoid (p a b i j : Paint) := p ≠ a ∧ p ≠ b ∧ p ≠ i ∧ p ≠ j

def Double (a b c i j k : Paint) :=
  ∃ x y, x ≠ y ∧ Avoid x a b i k ∧ Avoid y a c i j

def Meet (a b c i j k : F2) := (a = b ∧ i = j) ∨ (c = a ∧ k = i)

private theorem away_eq {a b c : F2} (ab : a ≠ b) (ac : a ≠ c) : b = c :=
  add_left_cancel (((f2_add_eq_one_iff_ne _ _).mpr ab).trans
    ((f2_add_eq_one_iff_ne _ _).mpr ac).symm)

private theorem choose {l r : F2} (d : l ≠ r) (u : F2) : u = l ∨ u = r := by
  by_cases e : u = l
  · exact .inl e
  exact .inr (away_eq (Ne.symm e) d)

theorem double_iff {l r a b c i j k : F2} (d : l ≠ r) :
    Double (l,a) (l,b) (l,c) (r,i) (r,j) (r,k) ↔ Meet a b c i j k := by
  constructor
  · rintro ⟨⟨u,s⟩,⟨v,t⟩,ne,⟨e,f,g,h⟩,m,n,o,p⟩
    rcases choose d u with rfl|rfl <;> rcases choose d v with rfl|rfl <;>
      simp only [ne_eq, Prod.mk.injEq, true_and] at *
    · exact (ne (away_eq (Ne.symm e) (Ne.symm m))).elim
    · exact .inl ⟨away_eq e f,away_eq o p⟩
    · exact .inr ⟨away_eq n m,away_eq h g⟩
    exact (ne (away_eq (Ne.symm g) (Ne.symm o))).elim
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨(l,1+a),(r,1+i),by simp [Avoid,d,Ne.symm d]⟩
  exact ⟨(r,1+k),(l,1+c),by simp [Avoid,d,Ne.symm d]⟩

/-- Two adjacent marked sites with the stated complete neighbour lists.
The rim runs a,k,b,i,c,j. Crossings with other pockets can only occur
at unmarked sites. -/
structure Twin (G : SimpleGraph V) (D : V → Prop) (x y a b c i j k : V) : Prop where
  inside : D x ∧ D y
  outside : ¬ D a ∧ ¬ D b ∧ ¬ D c ∧ ¬ D i ∧ ¬ D j ∧ ¬ D k
  one : ∀ w, G.Adj x w ↔ w = y ∨ w = a ∨ w = b ∨ w = i ∨ w = k
  two : ∀ w, G.Adj y w ↔ w = x ∨ w = a ∨ w = c ∨ w = i ∨ w = j

theorem Twin.read (h : Twin G D x y a b c i j k) (s : Sound G p x) (t : Sound G p y) :
    Double (p a) (p b) (p c) (p i) (p j) (p k) := by
  refine ⟨p x,p y,s ((h.one _).mpr (by simp)),?_,?_⟩
  · unfold Avoid
    exact ⟨s ((h.one _).mpr (by simp)),s ((h.one _).mpr (by simp)),
           s ((h.one _).mpr (by simp)),s ((h.one _).mpr (by simp))⟩
  unfold Avoid
  exact ⟨t ((h.two _).mpr (by simp)),t ((h.two _).mpr (by simp)),
         t ((h.two _).mpr (by simp)),t ((h.two _).mpr (by simp))⟩

theorem Twin.apply (h : Twin G D x y a b c i j k)
    (works : Double (p a) (p b) (p c) (p i) (p j) (p k)) :
    ∃ q, (∀ w, ¬ D w → q w = p w) ∧ Sound G q x ∧ Sound G q y ∧
      ∀ w, D w → Sound G p w → Sound G q w := by
  obtain ⟨u,v,ne,f,g⟩ := works
  obtain ⟨da,db,dc,di,dj,dk⟩ := h.outside
  have xy : x ≠ y := ((h.one _).mpr (Or.inl rfl)).ne
  let q (o : V) := if o = x then u else if o = y then v else p o
  have keep (o : V) (out : ¬ D o) : q o = p o := by
    have a : o ≠ x := fun e => out (e.symm ▸ h.inside.1)
    have b : o ≠ y := fun e => out (e.symm ▸ h.inside.2)
    simp [q,a,b]
  have xq : q x = u := by simp [q]
  have yq : q y = v := by simp [q,xy.symm]
  have s : Sound G q x := by
    intro w e
    rw [xq]
    rcases (h.one _).mp e with rfl|rfl|rfl|rfl|rfl
    · rwa [yq]
    · rw [keep _ da]; exact f.1
    · rw [keep _ db]; exact f.2.1
    · rw [keep _ di]; exact f.2.2.1
    rw [keep _ dk]; exact f.2.2.2
  have t : Sound G q y := by
    intro w e
    rw [yq]
    rcases (h.two _).mp e with rfl|rfl|rfl|rfl|rfl
    · rw [xq]; exact ne.symm
    · rw [keep _ da]; exact g.1
    · rw [keep _ dc]; exact g.2.1
    · rw [keep _ di]; exact g.2.2.1
    rw [keep _ dj]; exact g.2.2.2
  refine ⟨q,keep,s,t,?_⟩
  intro o inside good
  by_cases a₁ : o = x
  · exact a₁.symm ▸ s
  by_cases a₂ : o = y
  · exact a₂.symm ▸ t
  intro m om
  have n : m ≠ x := by
    rintro rfl
    have eq := (h.one _).mp om.symm
    grind
  have r : m ≠ y := by
    rintro rfl
    have eq := (h.two _).mp om.symm
    grind
  simpa only [q,ite_eq_right a₁,ite_eq_right a₂,ite_eq_right n,ite_eq_right r] using good om

end
end FourColor.HexTurn
