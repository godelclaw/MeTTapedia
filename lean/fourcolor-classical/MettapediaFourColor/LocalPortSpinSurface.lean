import MettapediaFourColor.LocalPortSpinWires

/-!
# The graph between the two edge sets
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

variable {n : ℕ} {A : Edges Base} {p q : Point n → Ink}

def link (n : ℕ) (A : Edges Base) (x y : Point n) : Prop :=
  (∃ e ∈ core ++ A, foot e.1 = x ∧ foot e.2 = y) ∨
  (∃ j : Fin n, ∃ e ∈ strip, window j e.1 = x ∧ window j e.2 = y) ∨
  (∃ i : Seam, seam (Fin.last n) i = x ∧ pole = y)

def net (n : ℕ) (A : Edges Base) : SimpleGraph (Point n) where
  Adj x y := x ≠ y ∧ (link n A x y ∨ link n A y x)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Bounds (H : SimpleGraph (Point n)) :=
  net n [] ≤ H ∧ H ≤ net n options

theorem limits : Bounds (net n chosen) := by
  constructor
  · have f {x y : Point n} (e : link n [] x y) : link n chosen x y := by
      rcases e with ⟨e,m,l,r⟩|u
      · exact .inl ⟨e,List.mem_append_left _ (by simpa using m),l,r⟩
      · exact .inr u
    exact fun _ _ e => ⟨e.1,e.2.imp f f⟩
  · have f {x y : Point n} (e : link n chosen x y) :
        link n options x y ∨ link n options y x := by
      rcases e with ⟨e,m,rfl,rfl⟩|u
      · rcases List.mem_append.mp m with t|t
        · exact .inl (.inl ⟨e,List.mem_append_left _ t,rfl,rfl⟩)
        rcases chosen_in _ t with d|d
        · exact .inl (.inl ⟨_,List.mem_append_right _ d,rfl,rfl⟩)
        · exact .inr (.inl ⟨_,List.mem_append_right _ d,rfl,rfl⟩)
      · exact .inl (.inr u)
    exact fun _ _ e => ⟨e.1,e.2.elim f (fun u => (f u).symm)⟩

theorem net_colour (a : Sat (core ++ A) (p ∘ foot))
    (b : ∀ j, Sat strip (p ∘ window j))
    (c : ∀ i, p (seam (Fin.last n) i) ≠ p pole) :
    Vertex.Proper (net n A) p := by
  have t {x y} (e : link n A x y) : p x ≠ p y := by
    rcases e with ⟨u,h,rfl,rfl⟩|⟨j,u,h,rfl,rfl⟩|⟨i,rfl,rfl⟩
    · exact a u h
    · exact b j u h
    · exact c i
  exact fun _ _ h => h.2.elim t (fun m => (t m).symm)

theorem spin_link (a : Stable spinA A) {x y : Point n} (l : link n A x y) :
    link n A (spin n x) (spin n y) := by
  rcases l with ⟨u,h,rfl,rfl⟩|⟨j,u,h,rfl,rfl⟩|⟨i,rfl,rfl⟩
  · exact .inl ⟨mapEnds spinA u,List.mem_append.mpr ((List.mem_append.mp h).imp
      (core_stable u) (a u)),rfl,rfl⟩
  · exact .inr (.inl ⟨j,mapEnds spinD u,strip_stable _ h,
      (spin_window _ _).symm,(spin_window _ _).symm⟩)
  · exact .inr (.inr ⟨spinS i,(spin_seam _ _).symm,rfl⟩)

theorem fifth_point : fifth (spin n) := by
  rintro (_|x)
  · rfl
  rcases x with i|⟨j,i⟩
  · exact congrArg foot (fifth_base i)
  · exact congrArg (tile j) ((show fifth spinB by unfold fifth; decide +kernel) i)


end
end FourColor.Augment.Local.Port.Vertex.Spin
