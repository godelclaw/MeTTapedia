import MettapediaFourColor.LocalClockParity

/-!
# A single missing vertex can force all four exterior classes to split

The numbered triangulation has a degree-five hole at 0. The input
colouring is specified on vertices 1 through 16. To keep even one
of its classes intact, merge that class to a single vertex. Two
vertices with a common triangle of neighbours must then agree.
In each of the four cases this rule eventually produces a loop.
-/

namespace FourColor.Augment.Local.Shadow

abbrev Dye := Fin 4
abbrev Net := List (ℕ × ℕ)

def E : Net :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),
   (1,2),(1,5),(1,6),(1,7),(2,3),(2,7),(2,8),
   (3,4),(3,8),(3,9),(3,10),(4,5),(4,10),(4,11),
   (5,6),(5,11),(5,12),(6,7),(6,12),(6,13),
   (7,8),(7,13),(7,14),(8,9),(8,14),(9,10),(9,14),(9,15),
   (10,11),(10,15),(10,16),(11,12),(11,16),(12,13),(12,16),
   (13,14),(13,15),(13,16),(14,15),(15,16)]

/-- Entry zero of this list is ignored. -/
def old (x : ℕ) : Dye :=
  List.getD ([0,2,3,0,3,1,0,1,2,1,2,0,3,2,3,0,1] : List Dye) x 0

def outside (x : ℕ) := 0 < x ∧ x ≤ 16

instance (x : ℕ) : Decidable (outside x) := by unfold outside; infer_instance

def Colours (c : ℕ → Dye) (g : Net) :=
  ∀ e ∈ g, c e.1 ≠ c e.2

instance (c : ℕ → Dye) (g : Net) : Decidable (Colours c g) := by
  unfold Colours; infer_instance

theorem initial : Colours old (E.filter fun e => e.1 != 0 && e.2 != 0) := by
  decide +kernel

def joined (g : Net) (a b : ℕ) : Bool := g.contains (a,b) || g.contains (b,a)

theorem Colours.diff {c : ℕ → Dye} {g : Net} (p : Colours c g)
    {a b} (e : joined g a b = true) : c a ≠ c b := by
  simp only [joined,Bool.or_eq_true,List.contains_iff_mem] at e
  exact e.elim (fun h => p _ h) (fun h => Ne.symm (p _ h))

def rename (g : Net) (f : ℕ → ℕ) : Net := g.map (fun e => (f e.1,f e.2))

theorem Colours.rename {c d : ℕ → Dye} {g : Net} (p : Colours c g) (f : ℕ → ℕ)
    (same : ∀ i, d (f i) = c i) : Colours d (Shadow.rename g f) := by
  intro e h
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp h
  exact (show d (f e.1) ≠ d (f e.2) by rw [same,same]; exact p e m)

theorem fourth (a b c x y : Dye) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c)
    (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c) : x = y := by
  revert a b c x y; decide +kernel

/-- At each step identify x with y using the common triangle 17,a,b. -/
abbrev Script := List (ℕ × ℕ × ℕ × ℕ)

def run (g : Net) : Script → Bool
  | [] => g.any fun e => e.1 == e.2
  | (x,y,a,b)::s =>
    joined g 17 a && joined g 17 b && joined g a b &&
    joined g x 17 && joined g x a && joined g x b &&
    joined g y 17 && joined g y a && joined g y b &&
    run (rename g (fun z => if z = x then y else z)) s

theorem conflict {c : ℕ → Dye} {g : Net} (p : Colours c g)
    (s : Script) (t : run g s = true) : False := by
  induction s generalizing g with
  | nil =>
    obtain ⟨e,h,k⟩ := List.any_eq_true.mp t
    exact p e h (congrArg c (eq_of_beq k))
  | cons e s ih =>
    obtain ⟨x,y,a,b⟩ := e
    simp only [run,Bool.and_eq_true] at t
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ab,ac⟩,bc⟩,xa⟩,xb⟩,xc⟩,ya⟩,yb⟩,yc⟩,l⟩ := t
    have eq := fourth _ _ _ _ _ (p.diff ab) (p.diff ac) (p.diff bc)
      (p.diff xa) (p.diff xb) (p.diff xc) (p.diff ya) (p.diff yb) (p.diff yc)
    refine ih (p.rename _ ?_) l
    intro z
    split
    · subst z; exact eq.symm
    rfl

def script (k : Dye) : Script :=
  match k with
  | 0 => [(14,2,7,8),(7,0,1,2),(9,0,2,8),(5,10,0,4),(13,10,12,16),(1,10,2,0)]
  | 1 => [(3,1,2,0),(4,2,1,0),(11,1,2,10),(13,1,6,12),(10,8,1,2),(8,1,14,15)]
  | 2 => [(6,11,5,12),(5,3,0,4),(16,3,11,12),(14,3,9,15),(7,4,3,11),(2,0,3,4)]
  | _ => [(13,1,6,7),(15,3,9,10),(11,3,10,16),(0,1,5,3)]

def collect (k : Dye) (x : ℕ) := if outside x ∧ old x = k then 17 else x

set_option maxHeartbeats 600000 in
-- Reduce four short sequences of identifications on the 45 edges.
theorem scripts : ∀ k : Dye, run (rename E (collect k)) (script k) = true := by
  decide +kernel

theorem split_class {c : ℕ → Dye} (p : Colours c E) (k : Dye) :
    ∃ x y, outside x ∧ outside y ∧ old x = k ∧ old y = k ∧ c x ≠ c y := by
  by_contra! h
  obtain ⟨x,t,f⟩ := (show ∀ i : Dye, ∃ v : Fin 17, outside v.val ∧ old v.val = i
    by decide +kernel) k
  let d := fun v => if v = 17 then c x else c v
  have q : Colours d E := by
    intro e l
    have a := (show ∀ e ∈ E, e.1 ≠ 17 ∧ e.2 ≠ 17 by decide +kernel) e l
    simp only [d,ite_eq_right a.1,ite_eq_right a.2]
    exact p e l
  refine conflict (q.rename (d := d) (collect k) ?_) (script k) (scripts k)
  intro z
  unfold collect
  split
  · rename_i hz
    have n : z ≠ 17 := by have := hz.1.2; omega
    simpa [d,n] using h x.val z t hz.1 f hz.2
  rfl

end FourColor.Augment.Local.Shadow
