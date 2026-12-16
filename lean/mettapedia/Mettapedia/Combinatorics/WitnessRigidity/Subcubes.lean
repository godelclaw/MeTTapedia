import Mettapedia.Combinatorics.WitnessRigidity.LayerPrices

/-!
# Axis-aligned subcubes of a formula fiber

A subcube fixes some leaf bits and leaves the rest arbitrary.
Every formula capable of forcing both constants has a pair of
such subcubes of total dimension one less than the number of
outside variables.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {P Q : D.Out → Prop} {R : E.Out → Prop} {i j : ℕ} {a b : Bool}

/-- Point and unrestricted factors over disjoint parts of the input tree. -/
inductive Box : (D : Diagram) → (D.Out → Prop) → ℕ → Prop
  | point {D : Diagram} (v : D.Out) : Box D (fun w => w = v) 0
  | free {D : Diagram} (t : Formula D) : Box D (fun _ => True) D.n
  | pair {D E : Diagram} {P : D.Out → Prop} {R : E.Out → Prop} {i j : ℕ} (a : Bool)
      (x : Box D P i) (y : Box E R j) :
      Box (node a D E) (fun w => P w.1 ∧ R w.2) (i+j)

theorem Box.of_iff (h : D.Box P i) (e : ∀ w, P w ↔ Q w) : D.Box Q i := by
  rwa [← funext fun w => propext (e w)]

open scoped Classical in
noncomputable def volume (D : Diagram) (P : D.Out → Prop) := Fintype.card {v // P v}

theorem volume_card (D : Diagram) (P : D.Out → Prop) [Fintype (Subtype P)] :
    D.volume P = Fintype.card (Subtype P) := by
  unfold volume
  congr 1
  exact Subsingleton.elim _ _

theorem Box.volume_eq (h : D.Box P i) : D.volume P = 2^i := by
  classical
  induction h with
  | point v => rw [volume_card,Fintype.card_subtype_eq,pow_zero]
  | free t =>
    rw [volume_card]
    exact (Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)).trans (env_card t)
  | @pair D E P R i j a _ _ ih ik =>
    rw [volume_card]
    exact (Fintype.card_congr (Equiv.subtypeProdEquivProd (p := P) (q := R))).trans
      ((Fintype.card_prod _ _).trans ((congrArg₂ Nat.mul ih ik).trans (pow_add _ _ _).symm))

theorem volume_mono (e : ∀ w, P w → Q w) : D.volume P ≤ D.volume Q := by
  classical
  exact Fintype.card_le_of_injective (fun x : {v // P v} => (⟨x.val,e x.val x.property⟩ :
    {v // Q v})) fun _ _ h => Subtype.ext (congrArg (fun z : {v // Q v} => z.val) h)

def cell (D : Diagram) (r : Code D.Live) : D.Out → Prop := fun v => D.cut v = r

noncomputable def mass (D : Diagram) (r : Code D.Live) := D.volume (D.cell r)

def Contains (D : Diagram) (b : Bool) (i : ℕ) :=
  ∃ P, D.Box P i ∧ ∀ w, P w → D.cut w = .inl b

theorem Contains.lower (h : D.Contains b i) : 2^i ≤ D.mass (.inl b) := by
  obtain ⟨P,x,e⟩ := h
  rw [← x.volume_eq]
  exact volume_mono e

theorem Contains.free_right (h : D.Contains a i) (t : Formula E) :
    (node a D E).Contains a (i+E.n) := by
  obtain ⟨P,x,e⟩ := h
  exact ⟨_,.pair a x (.free t),fun w hw =>
    (absorb_iff (x := D.cut w.1) (y := E.cut w.2)).mpr (.inl (e _ hw.1))⟩

theorem Contains.free_left (h : E.Contains a j) (t : Formula D) :
    (node a D E).Contains a (D.n+j) := by
  obtain ⟨R,x,e⟩ := h
  exact ⟨_,.pair a (.free t) x,fun w hw =>
    (absorb_iff (x := D.cut w.1) (y := E.cut w.2)).mpr (.inr (e _ hw.2))⟩

theorem Contains.fix_right (h : D.Contains (!a) i) (t : E.Forced (!a)) :
    (node a D E).Contains (!a) i := by
  obtain ⟨P,x,e⟩ := h
  obtain ⟨v,f⟩ := t
  exact ⟨_,.pair a x (.point v),fun w hw =>
    (neutral_iff (x := D.cut w.1) (y := E.cut w.2)).mpr
      ⟨e _ hw.1,(congrArg E.cut hw.2).trans f⟩⟩

theorem Contains.fix_left (h : E.Contains (!a) j) (t : D.Forced (!a)) :
    (node a D E).Contains (!a) j := by
  obtain ⟨R,x,e⟩ := h
  obtain ⟨v,f⟩ := t
  rw [← Nat.zero_add j]
  exact ⟨_,.pair a (.point v) x,fun w hw =>
    (neutral_iff (x := D.cut w.1) (y := E.cut w.2)).mpr
      ⟨(congrArg D.cut hw.1).trans f,e _ hw.2⟩⟩

theorem bool_split (a b : Bool) : b = a ∨ b = !a := by cases b <;> cases a <;> decide

theorem two_faces (t : Formula D) (h : ∀ b, D.Forced b) :
    ∃ d : Bool → ℕ, d false + d true + 1 = D.n ∧ ∀ b, D.Contains b (d b) := by
  induction t with
  | inner s =>
    obtain ⟨v,e⟩ := h false
    simp [inner] at e
  | outer s =>
    refine ⟨fun _ => 0,rfl,fun b => ⟨_,.point (b ^^ s),?_⟩⟩
    rintro _ rfl
    cases b <;> cases s <;> rfl
  | @node a D E t u ih ik =>
    obtain ⟨x,y⟩ := (h (!a)).neutral
    rcases (h a).absorber with l|r
    · obtain ⟨d,k,g⟩ := ih (fun b => by rcases bool_split a b with rfl|e; exact l; exact e.symm ▸ x)
      refine ⟨fun b => if b = a then d b + E.n else d b,?_,?_⟩
      · change _ = D.n + E.n
        cases a <;> simp <;> omega
      intro b
      rcases bool_split a b with e|e
      · subst b
        simpa using (g a).free_right u
      subst b
      simpa using (g (!a)).fix_right y
    obtain ⟨d,k,g⟩ := ik (fun b => by rcases bool_split a b with rfl|e; exact r; exact e.symm ▸ y)
    refine ⟨fun b => if b = a then D.n + d b else d b,?_,?_⟩
    · change _ = D.n + E.n
      cases a <;> simp <;> omega
    intro b
    rcases bool_split a b with e|e
    · subst b
      simpa using (g a).free_left t
    subst b
    simpa using (g (!a)).fix_left x

theorem constant_product (t : Formula D) (h : ∀ b, D.Forced b) :
    2^(D.n-1) ≤ D.mass (.inl false) * D.mass (.inl true) := by
  obtain ⟨d,e,k⟩ := two_faces t h
  rw [← e,Nat.add_sub_cancel,pow_add]
  exact Nat.mul_le_mul (k false).lower (k true).lower

noncomputable def peakMass (D : Diagram) := univ.sup D.mass

theorem le_peakMass (D : Diagram) (r) : D.mass r ≤ D.peakMass :=
  le_sup (f := D.mass) (mem_univ r)

theorem peak_lower (t : Formula D) (h : ∀ b, D.Forced b) :
    2^(D.n/2) ≤ D.peakMass := by
  obtain ⟨d,e,k⟩ := two_faces t h
  have large : ∃ b, D.n/2 ≤ d b := by
    by_cases v : D.n/2 ≤ d false
    · exact ⟨false,v⟩
    exact ⟨true,by omega⟩
  obtain ⟨b,hb⟩ := large
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hb).trans
    ((k b).lower.trans (D.le_peakMass _))

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
