import MettapediaFourColor.LocalRings

/-!
# A cylinder with six meridians

Number the triangle centres down each meridian by 0 through 2k+3.
The end rings have six positions. Interleaving successive inner levels
gives rings of twelve. Alternate meridian edges are the wires joining
these rings. The other meridian edges lie along a ring.
-/
namespace FourColor.Augment.Local.Barrel
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev V (k : ℕ) := Fin (2*k+4) × Fin 6
variable {k : ℕ} {x y : V k}

abbrev dep (x : V k) := x.1.val
abbrev col (x : V k) := x.2.val

def ht (x : V k) := (dep x+1)/2
abbrev cap (k i : ℕ) := i = 0 ∨ i = k+2
def len (k i : ℕ) := if cap k i then 6 else 12
def pos (x : V k) := if cap k (ht x) then col x else 2*col x + (dep x+1)%2

def point (k d j : ℕ) : V k :=
  (⟨min d (2*k+3), by omega⟩,⟨min j 5,by omega⟩)

def site (k i j : ℕ) : V k :=
  if cap k i then point k (2*i-1) j else point k (2*i-1 + j%2) (j/2)

def strip (x y : V k) := ht x = ht y ∧
  (follows (len k (ht x)) (pos x) (pos y) ∨ follows (len k (ht x)) (pos y) (pos x))

def wire (x y : V k) := col x = col y ∧ dep x / 2 = dep y / 2 ∧ dep x ≠ dep y

theorem strip.symm (e : strip x y) : strip y x :=
  ⟨e.1.symm, by rw [← e.1]; exact e.2.symm⟩

theorem wire.symm (e : wire x y) : wire y x := ⟨e.1.symm,e.2.1.symm,Ne.symm e.2.2⟩

theorem len_ok (k i : ℕ) : 0 < len k i ∧ len k i ≤ 12 ∧ Even (len k i) := by
  unfold len
  split <;> decide

def graph (k : ℕ) : SimpleGraph (V k) where
  Adj x y := wire x y ∨ strip x y
  symm := ⟨fun _ _ h => h.imp wire.symm strip.symm⟩
  loopless := by
    constructor
    rintro x (w|e)
    · exact w.2.2 rfl
    have d := e.2.elim id id
    exact d.parity (len_ok _ _).2.2 rfl

theorem coord {x y : V k} (a : dep x = dep y) (b : col x = col y) : x = y :=
  Prod.ext (Fin.ext a) (Fin.ext b)

theorem at_point {d j : ℕ} (a : d ≤ 2 * k + 3) (b : j < 6) :
    dep (point k d j) = d ∧ col (point k d j) = j :=
  ⟨min_eq_left a,min_eq_left (by omega)⟩

theorem at_site {i j : ℕ} (a : i < k + 3) (b : j < len k i) :
    ht (site k i j) = i ∧ pos (site k i j) = j := by
  unfold site
  unfold len at b
  split <;> rename_i d
  · simp only [d,ite_true] at b
    obtain ⟨u,v⟩ := at_point (k := k) (d := 2*i-1) (by omega) b
    have e : ht (point k (2*i-1) j) = i := by unfold ht; omega
    exact ⟨e,by simp [pos,e,d,v]⟩
  have t : 0 < i ∧ i < k+2 := by unfold cap at d; omega
  have r : j < 12 := by simpa [d] using b
  obtain ⟨u,v⟩ := at_point (k := k) (d := 2*i-1+j%2) (j := j/2) (by omega) (by omega)
  have e : ht (point k (2*i-1+j%2) (j/2)) = i := by unfold ht; omega
  exact ⟨e,by simp only [pos,e,d,ite_false,u,v]; omega⟩

theorem range (x : V k) : ht x < k+3 := by unfold ht dep; omega

theorem slot (x : V k) : pos x < len k (ht x) := by
  unfold pos len col
  split <;> omega

theorem lookup (x : V k) : site k (ht x) (pos x) = x := by
  unfold site pos cap ht dep col
  split <;> apply coord <;> simp only [dep,col,point] <;> omega

theorem wire_step (w : wire x y) : ht x ≠ ht y ∧ ht x ≤ ht y + 1 := by
  unfold wire at w
  unfold ht
  omega

theorem wire_iff : (graph k).Adj x y ∧ ht x ≠ ht y ↔ wire x y :=
  ⟨fun ⟨a,d⟩ => a.resolve_right (fun h => d h.1),fun w => ⟨.inl w,(wire_step w).1⟩⟩

theorem aux_iff : (graph k).Adj x y ∧ ht x = ht y ↔ strip x y :=
  ⟨fun ⟨a,d⟩ => a.resolve_left (fun h => (wire_step h).1 d),fun w => ⟨.inr w,w.1⟩⟩

def rings (k : ℕ) : Rings (graph k) ht pos (k+3) 12 where
  length := len k
  site := site k
  range := range
  slot := slot
  lookup := lookup
  bounded := fun i _ => len_ok k i
  on_row := fun _ _ a b => (at_site a b).1
  along := by
    intro i j a b
    obtain ⟨u,v⟩ := at_site (i := i) (j := j) a (by omega)
    obtain ⟨r,s⟩ := at_site a b
    exact .inr ⟨u.trans r.symm,.inl (.inl (by rw [s,v]))⟩
  within := fun _ _ a d => (aux_iff.mp ⟨a,d⟩).2
  step := fun _ _ a => a.elim (fun w => (wire_step w).2)
    (fun s => s.1.le.trans (Nat.le_succ _))
  wire := by
    intro x
    let d := 2*(dep x/2)+1-dep x%2
    have h : d ≤ 2*k+3 := by unfold d dep; omega
    obtain ⟨u,v⟩ := at_point h (j := col x) x.2.isLt
    refine ⟨point k d (col x),wire_iff.mpr ⟨v.symm,?_,?_⟩,?_⟩
    · rw [u]; unfold d; omega
    · rw [u]; unfold d; omega
    intro y e
    obtain ⟨p,q,r⟩ := wire_iff.mp e
    exact coord (by rw [u]; unfold d; omega) (p.symm.trans v.symm)

theorem column (a : dep y = dep x + 1) (b : col x = col y) : (graph k).Adj x y := by
  by_cases even : dep x % 2 = 0
  · exact .inl ⟨b,by omega,by omega⟩
  have h : ht x = ht y := by unfold ht; omega
  have i : ¬ cap k (ht x) := by unfold cap ht dep; unfold dep at a even; omega
  apply Or.inr
  refine ⟨h,.inl (.inl ?_)⟩
  simp [pos,← h,i,b]
  omega

theorem step (e : (graph k).Adj x y) : dep y ≤ dep x+1 := by
  rcases e with w|s
  · unfold wire at w; omega
  have := s.1
  unfold ht at this
  omega

end
end FourColor.Augment.Local.Barrel
