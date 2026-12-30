import MettapediaFourColor.HexTurnTutte

/-!
# Splitting each hexagon into one centre and three wings
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {I A B : Type} {a : I → Fin 3 → A} {b : I → Fin 3 → B}
  {flip : Side I → Side I}

abbrev Cell (I : Type) := I × Option (Fin 3)
abbrev Port (I : Type) := Cell I × Fin 3

def outer (e : Side I) : Port I :=
  ((e.1,some e.2.1), if e.2.2 then 2 else 1)

def join (f : Side I → Side I) : Port I → Port I
  | ((i,none),k) => ((i,some k),0)
  | ((i,some k),r) =>
      if r = 0 then ((i,none),k) else outer (f (i,k,decide (r = 2)))

theorem join_outer (f : Side I → Side I) (e : Side I) :
    join f (outer e) = outer (f e) := by
  rcases e with ⟨i,k,_|_⟩ <;> rfl

def Pulse (b : I → Fin 3 → B) (a : I → Fin 3 → A) (f : Side I → Side I) :=
  ∀ e, f (f e) = e ∧ f e ≠ e ∧ edge b a (f e) = edge b a e

theorem Pulse.back (h : Pulse b a flip) : Function.Involutive (join flip) := by
  rintro ⟨⟨i,_|k⟩,r⟩
  · rfl
  fin_cases r
  · rfl
  · change join flip (outer (flip (i,k,false))) = _
    rw [join_outer,(h _).1]
    rfl
  change join flip (outer (flip (i,k,true))) = _
  rw [join_outer,(h _).1]
  rfl

theorem Pulse.out (h : Pulse b a flip) (dist : ∀ i, Function.Injective (a i))
    (e : Side I) : (outer (flip e)).1 ≠ (outer e).1 := by
  obtain ⟨_,ne,eq⟩ := h e
  generalize flip e = s at eq ne ⊢
  rcases e with ⟨i,k,d⟩
  rcases s with ⟨j,r,t⟩
  intro same
  obtain ⟨rfl,rfl⟩ : j = i ∧ r = k := by simpa [outer] using same
  have E := dist j (congrArg Prod.snd eq)
  have st : ∀ k : Fin 3, step k ≠ step (step k) := by decide
  cases t <;> cases d
  · exact ne rfl
  · exact st _ E
  · exact st _ E.symm
  exact ne rfl

theorem Pulse.apart (h : Pulse b a flip) (dist : ∀ i, Function.Injective (a i))
    (t : Port I) : (join flip t).1 ≠ t.1 := by
  rcases t with ⟨⟨i,_|k⟩,r⟩
  · simp [join]
  fin_cases r
  · simp [join]
  · exact h.out dist (i,k,false)
  exact h.out dist (i,k,true)

/-- A corner bit gives differences along the two sides incident
at that corner. The other palette is held at zero. -/
def flux (a : I → Fin 3 → A) (x : A → F2) : Port I → F2
  | ((i,none),k) => eval a x i (step k)
  | ((i,some k),r) =>
      if r = 0 then eval a x i (step k)
      else x (a i (if r = 2 then step (step k) else step k))

theorem flux_outer (x : A → F2) (e : Side I) :
    flux a x (outer e) = x (edge b a e).2 := by
  rcases e with ⟨i,k,_|_⟩ <;> rfl

theorem Pulse.same (h : Pulse b a flip) (x : A → F2) (t : Port I) :
    flux a x (join flip t) = flux a x t := by
  have rim (e : Side I) : flux a x (outer (flip e)) = flux a x (outer e) := by
    rw [flux_outer (b := b),flux_outer (b := b),(h e).2.2]
  rcases t with ⟨⟨i,_|k⟩,r⟩
  · rfl
  fin_cases r
  · rfl
  · exact rim (i,k,false)
  exact rim (i,k,true)

theorem flux_even (a : I → Fin 3 → A) (x : A → F2) (t : Cell I) :
    ∑ r, flux a x (t,r) = 0 := by
  rcases t with ⟨i,_|k⟩
  · rw [Fin.sum_univ_three]
    exact (by decide +kernel : ∀ y : Fin 3 → F2,
      gap y 1 + gap y 2 + gap y 0 = 0) (x ∘ a i)
  rw [Fin.sum_univ_three]
  exact (by decide +kernel : ∀ y z : F2, y + z + y + z = 0)
    (x (a i (step k))) (x (a i (step (step k))))

end
end FourColor.HexTurn.Net
