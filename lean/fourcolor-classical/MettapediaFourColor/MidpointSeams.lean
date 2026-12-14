import MettapediaFourColor.JointEdgeSwitch

/-!
# Translating independently coloured patches across shared edges

Use the Klein four colours of Gonthier and Werner via Emery's port. A
translation adds the same colour to every vertex in one patch. It changes
neither inequalities nor midpoint colours. On a shared edge, matching
midpoints determines a unique relative translation. Around a circuit these
translations must sum to zero. The closed-walk theorem of JointEdgeSwitch
then supplies simultaneous choices for all the patches.
-/
namespace FourColor.MidpointSeams

open SimpleGraph JointEdgeSwitch

theorem triangle (a b c : Color) : (a + b) + (a + c) = b + c := by
  rw [add_add_add_comm, Color.add_self, zero_add]

theorem seam (a b c d : Color) : a + b = c + d ↔ a + c = b + d := by
  rw [← Color.add_eq_zero_iff, add_add_add_comm, Color.add_eq_zero_iff]

/-- Exactly the translations that align the first endpoint also align the
second if the two midpoint colours agree. -/
theorem align (a b c d : Color) :
    a + b = c + d ↔ ∃! t, t + a = c ∧ t + b = d := by
  rw [seam]
  constructor
  · intro h
    refine ⟨a + c, ⟨?_,?_⟩,?_⟩
    · rw [add_comm a c, add_assoc, Color.add_self, add_zero]
    · rw [h, add_comm b d, add_assoc, Color.add_self, add_zero]
    · rintro t ⟨ht,_⟩
      rw [← ht, add_comm t, ← add_assoc, Color.add_self, zero_add]
  · rintro ⟨t,⟨rfl,rfl⟩,_⟩
    rw [add_comm t a, add_comm t b, ← add_assoc, ← add_assoc, Color.add_self,
      Color.add_self, zero_add]

variable {V I : Type*} {G : SimpleGraph V} {H : SimpleGraph I}

/-- Patches cover vertices and edges of G. Each adjacency in H specifies
one ordered shared edge. All appearances of a vertex must be connected by
seams carrying that vertex. There is no tree or width hypothesis on H. -/
structure Cover (G : SimpleGraph V) (H : SimpleGraph I) where
  inside : I → V → Prop
  vertex : ∀ x, ∃ i, inside i x
  edge : ∀ x y, G.Adj x y → ∃ i, inside i x ∧ inside i y
  first : I → I → V
  second : I → I → V
  order : ∀ i j, H.Adj i j → first i j = first j i ∧ second i j = second j i
  shared : ∀ i j, H.Adj i j → ∀ x, x = first i j ∨ x = second i j → inside i x ∧ inside j x
  actual : ∀ i j, H.Adj i j → G.Adj (first i j) (second i j)
  through : ∀ x i j, inside i x → inside j x →
    Relation.ReflTransGen (fun k l => H.Adj k l ∧ (x = first k l ∨ x = second k l)) i j

variable (P : Cover G H) (f : I → V → Color)

/-- Values of f away from their own patch play no role. -/
def Proper : Prop :=
  ∀ i x y, P.inside i x → P.inside i y → G.Adj x y → f i x ≠ f i y

def Match : Prop := ∀ i j, H.Adj i j →
  f i (P.first i j) + f i (P.second i j) = f j (P.first i j) + f j (P.second i j)

def offset (i j : I) := f i (P.first i j) + f j (P.first i j)

/-- An exact criterion for assembling the prescribed fields up to one
translation per patch. Both conditions refer only to shared edges. -/
theorem assembly_iff (connected : H.Connected) (root : I) (proper : Proper P f) :
    (∃ (t : I → Color) (C : G.Coloring Color), t root = 0 ∧
      ∀ i x, P.inside i x → C x = t i + f i x) ↔
      Match P f ∧ Closed (G := H) (offset P f) := by
  classical
  have symmetry (i j : I) (e : H.Adj i j) : offset P f i j = offset P f j i := by
    unfold offset
    rw [(P.order i j e).1,add_comm]
  have integrate := integrates_iff connected root 0 (offset P f) symmetry
  constructor
  · rintro ⟨t,C,start,field⟩
    have both (i j : I) (e : H.Adj i j) (x : V)
        (hit : x = P.first i j ∨ x = P.second i j) : t i + t j = f i x + f j x := by
      obtain ⟨hi,hj⟩ := P.shared i j e x hit
      exact (seam _ _ _ _).mp ((field i x hi).symm.trans (field j x hj))
    exact ⟨fun i j e => (seam _ _ _ _).mpr
      ((both i j e _ (.inl rfl)).symm.trans (both i j e _ (.inr rfl))),
      integrate.mp ⟨t,start,fun i j e => both i j e _ (.inl rfl)⟩⟩
  · rintro ⟨agree,zero⟩
    obtain ⟨t,start,delta⟩ := integrate.mpr zero
    have coherent (x : V) (i j : I) (hi : P.inside i x) (hj : P.inside j x) :
        t i + f i x = t j + f j x := by
      have path := P.through x i j hi hj
      clear hi hj
      induction path with
      | refl => rfl
      | @tail k l _ step ih =>
        refine ih.trans ((seam _ _ _ _).mpr ?_)
        rcases step with ⟨e, h | h⟩
        · rw [h]; exact delta k l e
        · rw [h]; exact (delta k l e).trans ((seam _ _ _ _).mp (agree k l e))
    let owner (x : V) := (P.vertex x).choose
    let field (x : V) := t (owner x) + f (owner x) x
    have value (i : I) (x : V) (h : P.inside i x) : field x = t i + f i x :=
      coherent x _ _ (P.vertex x).choose_spec h
    refine ⟨t,.mk field ?_,start,value⟩
    intro x y e
    obtain ⟨i,hx,hy⟩ := P.edge x y e
    rw [value i x hx, value i y hy]
    exact fun equal => proper i x y hx hy e (add_left_cancel equal)

end FourColor.MidpointSeams
