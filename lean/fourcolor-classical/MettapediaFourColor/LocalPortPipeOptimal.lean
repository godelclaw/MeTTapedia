import MettapediaFourColor.LocalPortPipeNative

/-!
# Exact edge width for actual Kempe walks

One exchange can attain the least total Hamming distance to a filling.
Allowing up to three exchanges attains the optimal maximum step size
among walks of any length.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 4096
variable {n k : ℕ} {p q : Paint n} {f g : Field n}

def edits (p q : Paint n) :=
  ∑ e ∈ (graph n).edgeFinset.erase (gap n), bit (p e) (q e)

def Step (k : ℕ) (p q : Paint n) :=
  Move (graph n) (P 0) (T 0) p q ∧ edits p q ≤ k

def Split (p : Paint n) := p s(P 0, P 1) ≠ p s(P 0, P 4)

theorem split_iff (o : Opened (graph n) (P 0) (T 0) p) : Split p ↔ Exit (read p) := by
  have t : Split p ↔ (read p).pent 0 ≠ (read p).pent 4 := by
    unfold Split
    rw [Sym2.eq_swap (a := P 0) (b := P 4)]
    rfl
  exact t.trans ⟨(read_legal o).exit,And.left⟩

theorem edits_write (f g : Field n) : edits (write f) (write g) = cost f g := by
  rw [edits,← read_cost,roundtrip,roundtrip]

theorem lift_steps (w : Relation.ReflTransGen (Limited k) f g) :
    Relation.ReflTransGen (Step k) (write f) (write g) := by
  induction w with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨⟨a,m⟩,b⟩ := step
    exact ih.tail ⟨m.move, by rw [edits_write]; exact b⟩

theorem forget (w : Relation.ReflTransGen (Step k) p q) :
    Walk (graph n) (P 0) (T 0) p q := by
  induction w with
  | refl => exact .refl
  | tail _ d ih => exact ih.tail d.1

theorem optimal_native (pos : 1 ≤ n) : (∃ h,
    Relation.ReflTransGen (Step k) (write (start n 1)) h ∧ Split h) ↔
    4 * (n + 1) ≤ k := by
  constructor
  · rintro ⟨h,w,e⟩
    by_contra! less
    suffices t : Opened (graph n) (P 0) (T 0) h ∧ Solid (read h) red from
      (read_legal t.1).no_exit t.2 ((split_iff t.1).mp e)
    clear e
    induction w with
    | refl => exact ⟨(start_legal n 1).opened,by rw [roundtrip]; exact start_solid n 1⟩
    | @tail p q _ d ih =>
      obtain ⟨⟨a,r,c⟩,small⟩ := d
      have o := c.opened ih.1
      refine ⟨o,?_⟩
      by_contra u
      have l := crossing (read_legal ih.1) (read_legal o) ih.2 u
      rw [read_cost] at l
      exact less.not_ge (l.trans small)
  intro h
  obtain ⟨g,w,e⟩ := (optimal pos).mpr h
  have l := lift_steps w
  have u : Walk (graph n) (P 0) (T 0) (write (start n 1)) (write g) := by
    exact forget l
  exact ⟨_,l,(split_iff (preserved (start_legal n 1).opened u)).mpr
    (by rw [roundtrip]; exact e)⟩

theorem direct_native (n : ℕ) :
    Move (graph n) (P 0) (T 0) (write (start n 1)) (write (straight n)) ∧
    Split (write (straight n)) ∧
    edits (write (start n 1)) (write (straight n)) = 4 * (n + 1) + 3 ∧
    ∀ q, Opened (graph n) (P 0) (T 0) q → Split q →
      4 * (n + 1) + 3 ≤ edits (write (start n 1)) q := by
  obtain ⟨m,e⟩ := straight_exit n
  refine ⟨m.move,(split_iff m.after.opened).mpr (by rw [roundtrip]; exact e),
    (edits_write _ _).trans (straight_cost n),?_⟩
  intro q h s
  rw [edits,← read_cost,roundtrip]
  exact direct m.before (read_legal h) (start_solid n 1) ((split_iff h).mp s)

end
end FourColor.Augment.Local.Port.Pipe
