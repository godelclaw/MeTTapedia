import MettapediaFourColor.BoundaryTriangleRepair
import MettapediaFourColor.HeawoodAssembly

/-!
# Two triangles with one shared edge

Read the faces as (z,w,x) and (w,z,y). Reading the other face
backwards would interchange the two sign conclusions.
-/

namespace FourColor.TriangleHinge

open SphericalTurns
noncomputable section

def label : Color → K
  | .c0 | .c1 => 0
  | .c2 => 1
  | .c3 => 2

theorem read_name : ∀ i, label (HeawoodAssembly.name i) = i := by decide +kernel

def turn (a b c : Color) : K := label (b+c) - label (a+b)

theorem read_step {a b c : Color} {i j : K}
    (first : a + b = HeawoodAssembly.name i) (second : b + c = HeawoodAssembly.name j) :
    turn a b c = j-i := by rw [turn, first, second, read_name, read_name]

def legal (x z y w : Color) : Prop :=
  x ≠ z ∧ z ≠ y ∧ y ≠ w ∧ w ≠ x ∧ z ≠ w

def boundary (x z y w : Color) : Color × Color × Color × Color :=
  (x+z,z+y,y+w,w+x)

def folded (x z y w : Color) : Prop :=
  ∃ a b : Color, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ boundary x z y w = (a,a,b,b)

def crosses (x z y w : Color) : Prop :=
  ∃ a b : Color, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ boundary x z y w = (a,b,a,b)

set_option maxHeartbeats 1500000 in
-- The kernel considers all 256 ordered colour assignments.
private theorem table : ∀ x z y w : Color, x ≠ z → z ≠ y → y ≠ w → w ≠ x → z ≠ w →
    turn z w x ≠ 0 ∧
    ((x = y ∧ x+z ≠ w+x ∧ z+y = x+z ∧ y+w = w+x ∧ turn z w x = -turn w z y) ∨
     (x ≠ y ∧ x+z ≠ z+y ∧ y+w = x+z ∧ w+x = z+y ∧ turn z w x = turn w z y ∧ x+y = z+w)) := by
  decide +kernel

theorem classify {x z y w : Color} (h : legal x z y w) :
    turn z w x ≠ 0 ∧
    ((x = y ∧ folded x z y w ∧ turn z w x = -turn w z y) ∨
     (x ≠ y ∧ crosses x z y w ∧ turn z w x = turn w z y ∧ x+y = z+w)) := by
  obtain ⟨xz,zy,yw,wx,zw⟩ := h
  have nz : ∀ a b : Color, a ≠ b → a+b ≠ 0 := by decide +kernel
  obtain ⟨t,cases⟩ := table x z y w xz zy yw wx zw
  refine ⟨t,?_⟩
  rcases cases with ⟨eq,d,u,v,s⟩|⟨ne,d,u,v,s,e⟩
  · exact .inl ⟨eq,⟨_,_,nz _ _ xz,nz _ _ wx,d,by rw [boundary,u,v]⟩,s⟩
  · exact .inr ⟨ne,⟨_,_,nz _ _ xz,nz _ _ zy,d,by rw [boundary,u,v]⟩,s,e⟩

theorem switch_iff {x z y w : Color} (h : legal x z y w) :
    (legal z y w x ↔ x ≠ y) ∧ (x ≠ y ↔ crosses x z y w) ∧
    (x = y ↔ folded x z y w) ∧ (x ≠ y ↔ turn z w x = turn w z y) := by
  refine ⟨⟨fun h' => h'.2.2.2.2.symm,
    fun ne => ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.1,ne.symm⟩⟩,?_⟩
  have f : folded x z y w → x = y := by
    rintro ⟨a,b,_,_,_,e⟩
    simp only [boundary, Prod.mk.injEq] at e
    by_contra ne
    exact (restore x z y).2.mpr ne (e.1.trans e.2.1.symm)
  have c : crosses x z y w → x ≠ y := by
    rintro ⟨a,b,_,_,d,e⟩
    simp only [boundary, Prod.mk.injEq] at e
    exact (restore x z y).2.mp (by rw [e.1,e.2.1]; exact d)
  obtain ⟨nz,p⟩ := classify h
  have odd : ∀ k : K, k ≠ 0 → k ≠ -k := by decide +kernel
  rcases p with ⟨eq,u,s⟩ | ⟨ne,u,s,_⟩
  · exact ⟨⟨fun ne => (ne eq).elim,c⟩,⟨fun _ => u,f⟩,
      ⟨fun ne => (ne eq).elim,fun same => (odd _ nz (by rwa [← same] at s)).elim⟩⟩
  · exact ⟨⟨fun _ => u,c⟩,⟨fun eq => (ne eq).elim,f⟩,⟨fun _ => s,fun _ => ne⟩⟩

/-- The assignments on the two sides of the test agree as sets, even
after a change of exterior parameters. Taking an intersection over sites
therefore retains one assignment for the entire assembly. -/
theorem shared {A B I : Type*} (context : B → A)
    (x z y w : I → A → Color) (P Q : I → A → Prop)
    (h : ∀ i a, legal (x i a) (z i a) (y i a) (w i a)) :
    {b | ∀ i, (P i (context b) ∧ x i (context b) = y i (context b)) ∨
              (Q i (context b) ∧ x i (context b) ≠ y i (context b))} =
    {b | ∀ i, (P i (context b) ∧ folded (x i (context b)) (z i (context b))
                  (y i (context b)) (w i (context b))) ∨
              (Q i (context b) ∧ crosses (x i (context b)) (z i (context b))
                  (y i (context b)) (w i (context b)))} := by
  ext b
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  obtain ⟨_,ne,eq,_⟩ := switch_iff (h i (context b))
  exact or_congr (and_congr_right fun _ => eq) (and_congr_right fun _ => ne)

end
end FourColor.TriangleHinge
