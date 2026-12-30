import MettapediaFourColor.HexTurnBridge

/-!
# Each palette has only ordinary edges and ternary clauses
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Finset
variable {V I : Type} {G : SimpleGraph V} {D : V → Prop}
  {l p q : V → F2} {a b : I → Fin 3 → V} {k u : I → Fin 3}
  {M : I → Fin 3 → Prop} {d e : I → Fin 3 → F2} {i : I} {r : Fin 3}

open FourColor.Augment.Local Port.Dual
variable {shape : I → Shape} {S : I → V → Prop}

/-- At a double opening the root must equal another bit. At a
triangle, a private triple has to vary. A shared triple always has
two equal bits. -/
def LocalTest (shape : Shape) (d : F2) (u : Fin 3 → F2) :=
  if shape = .twins then u 0 = u 1 ∨ u 2 = u 0
  else d = 0 ∨ ¬ (u 0 = u 1 ∧ u 1 = u 2)

private theorem eq_of_zero {a b : F2} (h : a + b = 0) : a = b :=
  add_right_cancel (h.trans (zmod2_add_self _).symm)

theorem local_iff (s : Shape) (x : F2) (twin : s = .twins → x = 0) (u : Fin 3 → F2) :
    LocalTest s x u ↔ ∃ k, s.permits k ∧ gap u k = x := by
  by_cases h : s = .twins
  · rw [twin h]
    simp only [LocalTest,ite_eq_left h]
    constructor
    · rintro (d|d)
      · exact ⟨0,.inr (.inl rfl),(congrArg₂ (· + ·) d rfl).trans (zmod2_add_self _)⟩
      exact ⟨2,.inr (.inr rfl),(congrArg₂ (· + ·) d rfl).trans (zmod2_add_self _)⟩
    rintro ⟨k,w,d⟩
    rcases w.resolve_left (not_not.mpr h) with rfl|rfl
    · exact .inl (eq_of_zero d)
    exact .inr (eq_of_zero d)
  simp only [LocalTest,ite_eq_right h]
  constructor
  · intro test
    rcases (by decide : ∀ x : F2, x = 0 ∨ x = 1) x with rfl|rfl
    · have eq := (by decide : ∀ a b c : F2, a = b ∨ b = c ∨ c = a) (u 0) (u 1) (u 2)
      rcases eq with e|e|e
      · exact ⟨0,.inl h,show u 0 + u 1 = 0 by rw [e,zmod2_add_self]⟩
      · exact ⟨1,.inl h,show u 1 + u 2 = 0 by rw [e,zmod2_add_self]⟩
      exact ⟨2,.inl h,show u 2 + u 0 = 0 by rw [e,zmod2_add_self]⟩
    have d := test.resolve_left one_ne_zero
    by_cases e : u 0 = u 1
    · exact ⟨1,.inl h,(f2_add_eq_one_iff_ne _ _).mpr (fun f => d ⟨e,f⟩)⟩
    exact ⟨0,.inl h,(f2_add_eq_one_iff_ne _ _).mpr e⟩
  rintro ⟨k,_,d⟩
  by_cases z : x = 0
  · exact .inl z
  refine .inr fun e => z (d.symm.trans ?_)
  have c (j : Fin 3) : u j = u 1 := by
    fin_cases j
    · exact e.1
    · rfl
    exact e.2.symm
  exact (congrArg₂ (· + ·) (c k) (c (step k))).trans (zmod2_add_self _)

theorem Shape.same_site (s : Shape) (x y : Fin 3 → F2) :
    s.satisfies x y ↔
      ∃ k, s.permits k ∧ gap x k = s.request.1 ∧ gap y k = s.request.2 := by
  have eq {a b : F2} (h : a = b) : a + b = 0 := by rw [h,zmod2_add_self]
  constructor
  · cases s with
    | twins =>
      rintro (⟨d,e⟩|⟨d,e⟩)
      · exact ⟨0,.inr (.inl rfl),eq d,eq e⟩
      exact ⟨2,.inr (.inr rfl),eq d,eq e⟩
    | left =>
      rintro (⟨d,e⟩|⟨d,e⟩|⟨d,e⟩)
      · exact ⟨0,.inl (by decide),(f2_add_eq_one_iff_ne _ _).mpr d,eq e⟩
      · exact ⟨1,.inl (by decide),(f2_add_eq_one_iff_ne _ _).mpr d,eq e⟩
      exact ⟨2,.inl (by decide),(f2_add_eq_one_iff_ne _ _).mpr d,eq e⟩
    | right =>
      rintro (⟨d,e⟩|⟨d,e⟩|⟨d,e⟩)
      · exact ⟨0,.inl (by decide),eq e,(f2_add_eq_one_iff_ne _ _).mpr d⟩
      · exact ⟨1,.inl (by decide),eq e,(f2_add_eq_one_iff_ne _ _).mpr d⟩
      exact ⟨2,.inl (by decide),eq e,(f2_add_eq_one_iff_ne _ _).mpr d⟩
  rintro ⟨k,t,d,e⟩
  by_cases r : k = 0 ∨ k = 2
  · exact s.hit _ _ _ r d e
  have k1 : k = 1 := by fin_cases k <;> simp_all
  subst k
  cases s with
  | twins => exact ((t.resolve_right r) rfl).elim
  | left => exact .inr (.inl ⟨(f2_add_eq_one_iff_ne _ _).mp d,eq_of_zero e⟩)
  | right => exact .inr (.inl ⟨(f2_add_eq_one_iff_ne _ _).mp e,eq_of_zero d⟩)

def OneSide (G : SimpleGraph V) (D : V → Prop) (l : V → F2)
    (c : F2) (a : I → Fin 3 → V) (shape : I → Shape) (d : Shape → F2) :=
  ∃ p, Clean G D l c p ∧ ∀ i, LocalTest (shape i) (d (shape i)) (p ∘ a i)

theorem OneSide.plan {c : F2} {val : Shape → F2} (twin : val .twins = 0)
    (h : OneSide G D l c a shape val) :
    ∃ k, Plan G D l c a (fun i => (shape i).permits) (fun i _ => val (shape i)) k := by
  obtain ⟨p,hp,h⟩ := h
  choose j data using fun i =>
    (local_iff (shape i) (val (shape i)) (fun e => e.symm ▸ twin) (p ∘ a i)).mp (h i)
  exact ⟨j,p,hp,data⟩

end
end FourColor.HexTurn
