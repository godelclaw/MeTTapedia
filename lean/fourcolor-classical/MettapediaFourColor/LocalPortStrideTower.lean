import MettapediaFourColor.LocalPortStrideAxes

/-!
# An eight-position collar of arbitrary depth

Four petals sit between the hub and the first octagon. Alternating
octagons use the two words 01313102 and 20202313. Two adjacent poles
close the last one. Only the colour of the first pole varies.

Each side of the annulus between two consecutive octagons is read
from the same small edge relation. This also supplies a height function
changing by at most one on every edge.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Tower
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

section

abbrev Mark := Fin 7 ⊕ Bool × Fin 8
abbrev Point (n : ℕ) := Fin 7 ⊕ Fin (n + 1) × Bool × Fin 8

variable {n : ℕ}
abbrev cap (j : Fin 7) : Point n := .inl j
abbrev row (k : Fin (n + 1)) (j : Fin 8) : Point n := .inr (k,false,j)
abbrev back (k : Fin (n + 1)) (j : Fin 8) : Point n := .inr (k,true,j)
abbrev rim (j : Fin 8) : Point n := row 0 j

def mark : Point n → Mark
  | .inl i => .inl i
  | .inr (_,x) => .inr x

def level : Point n → ℕ
  | .inl i => if i < 5 then 0 else 2*n+2
  | .inr (j,false,_) => 2*j.val
  | .inr (j,true,_) => 2*j.val+1

def inside : Mark → Bool
  | .inl i => decide (i < 5)
  | .inr _ => false

/-- Petal i sees contacts i and i+1. The end petals also see their terminals.
At the other end the poles meet the arcs 0 to 4 and 4 to 0. -/
def meet (i : Fin 7) (b : Bool) (j : Fin 8) : Prop :=
  if b then (i = 5 ∧ j ≤ 4) ∨ (i = 6 ∧ (4 ≤ j ∨ j = 0))
  else if i = 0 then j = 0 ∨ 6 ≤ j
  else i < 5 ∧ (j.val = i.val ∨ j.val = i.val+1 ∨ (i = 1 ∧ j = 0) ∨ (i = 4 ∧ j = 6))

def arc (x y : Mark) : Prop :=
  match x,y with
  | .inl i,.inl j =>
    (i = 0 ∧ j ≠ 0 ∧ j < 5) ∨ (1 ≤ i ∧ i < 4 ∧ j.val = i.val+1) ∨ (i = 5 ∧ j = 6)
  | .inl i,.inr (b,j) => meet i b j
  | .inr (b,i),.inr (c,j) =>
    (b = c ∧ j = i+1) ∨ (b = false ∧ c = true ∧ (j = i ∨ i = j+1))
  | _,_ => False

instance (i b j) : Decidable (meet i b j) := by unfold meet; infer_instance
instance (x y) : Decidable (arc x y) := by
  rcases x with x|⟨b,x⟩ <;> rcases y with y|⟨c,y⟩ <;> unfold arc <;> infer_instance

def edge (x y : Mark) := arc x y ∨ arc y x
instance (x y) : Decidable (edge x y) := by unfold edge; infer_instance

theorem irreflexive : ∀ i, ¬edge i i := by decide +kernel

def graph (n : ℕ) : SimpleGraph (Point n) where
  Adj i j := edge (mark i) (mark j) ∧ level i ≤ level j + 1 ∧ level j ≤ level i + 1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => irreflexive _ h.1⟩

abbrev A : Ink := (1,0)
abbrev M : Ink := (0,1)
abbrev X : Ink := (1,1)

def shade (s : Bool) : Mark → Ink
  | .inl i => if i = 5 then (if s then X else A) else 0
  | .inr (false,i) => ![0,A,X,A,X,A,0,M] i
  | .inr (true,i) => ![M,0,M,0,M,X,A,X] i

def field (s : Bool) : Point n → Ink := shade s ∘ mark

def fstCol : Tile (Point n) := ⟨cap 1,cap 2,rim 3,rim 2⟩
def sndCol : Tile (Point n) := ⟨cap 3,cap 4,rim 5,rim 4⟩
abbrev hole : Point n → Prop := Hole (cap 0) [fstCol,sndCol]
abbrev outside (n : ℕ) := erase (graph n) hole

theorem deleted (x : Point n) : hole x ↔ inside (mark x) = true := by
  rcases x with i|⟨j,b,t⟩
  · fin_cases i <;> simp [hole,Hole,sites,inside,mark,fstCol,sndCol,cap]
  simp [hole,Hole,sites,inside,mark,fstCol,sndCol,cap]

set_option maxHeartbeats 1200000 in
-- Check the two colourings on the 23 kinds of vertices.
theorem pigment : ∀ s i j, inside i = false → inside j = false →
    edge i j → shade s i ≠ shade s j := by decide +kernel

theorem proper (n : ℕ) (s) : Vertex.Proper (outside n) (field s) := by
  intro i j e
  exact pigment s _ _ (Bool.eq_false_iff.mpr (mt (deleted i).mpr e.1))
    (Bool.eq_false_iff.mpr (mt (deleted j).mpr e.2.1)) e.2.2.1

theorem stripe (n : ℕ) (s) :
    Stripe (field (n := n) s) (rim 0) (rim 1) fstCol [sndCol] (rim 6) (rim 7) := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (0 : Ink) ≠ A; decide
  · change (0 : Ink) ≠ X; decide
  · change (0 : Ink) ≠ M; decide
  · change A ≠ X; decide
  · change A ≠ M; decide
  · change M ≠ X; decide
  · intro j e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl <;> rfl
  · intro j e
    rw [List.mem_singleton.mp e]
    rfl

end

/-!
## The four petals at the start of every collar
-/
section

variable {n : ℕ}

def base : Mark → Point n
  | .inl i => cap i
  | .inr (b,i) => .inr (0,b,i)

theorem low {y : Point n} (e : level y ≤ 1) : y = base (mark y) := by
  rcases y with i|⟨j,b,t⟩
  · rfl
  have eq : j = 0 := by
    apply Fin.ext
    change j.val = 0
    cases b <;> simp only [level] at e <;> omega
  subst j
  rfl

theorem near {i : Fin 7} (lo : i < 5) {y : Point n} (e : (graph n).Adj (cap i) y)
    (P : Mark → Prop) (known : ∀ j, edge (.inl i) j → P j)
    (Q : Point n → Prop) (lift : ∀ j, P j → Q (base j)) : Q y := by
  have first : level (cap (n := n) i) = 0 := by simp [level,lo]
  have z := e.2.2
  rw [first] at z
  exact (low z).symm ▸ lift _ (known (mark y) e.1)

abbrev atRim (i : Fin 8) : Mark := .inr (false,i)

theorem outlets (n : ℕ) :
    Layout (graph n) (cap 0) (rim 0) (rim 1) [fstCol,sndCol] (rim 6) (rim 7) := by
  have on (j) : ¬ hole (rim (n := n) j) := by rw [deleted]; exact Bool.false_ne_true
  refine ⟨.next ?_ ?_ (.next ?_ ?_ .stop),?_,?_,?_,on _,on _,on _,on _,?_⟩
  · intro j e
    refine near (i := 1) (by decide) e (fun x =>
      x = atRim 0 ∨ x = atRim 1 ∨ x = .inl 0 ∨ x = atRim 2 ∨ x = .inl 2)
      (by decide +kernel)
      (fun j => j = rim 0 ∨ j = rim 1 ∨ j = cap 0 ∨ j = rim 2 ∨ j = cap 2) ?_
    rintro _ (rfl|rfl|rfl|rfl|rfl)
    exacts [.inl rfl,.inr (.inl rfl),.inr (.inr (.inl rfl)),.inr (.inr (.inr (.inl rfl))),
      .inr (.inr (.inr (.inr rfl)))]
  · intro j e
    refine near (i := 2) (by decide) e (fun x =>
      x = .inl 1 ∨ x = atRim 3 ∨ x = .inl 0 ∨ x = atRim 2 ∨ x = .inl 3)
      (by decide +kernel)
      (fun j => j = cap 1 ∨ j = rim 3 ∨ j = cap 0 ∨ j = rim 2 ∨ j = cap 3) ?_
    rintro _ (rfl|rfl|rfl|rfl|rfl)
    exacts [.inl rfl,.inr (.inl rfl),.inr (.inr (.inl rfl)),.inr (.inr (.inr (.inl rfl))),
      .inr (.inr (.inr (.inr rfl)))]
  · intro j e
    refine near (i := 3) (by decide) e (fun x =>
      x = .inl 2 ∨ x = atRim 3 ∨ x = .inl 0 ∨ x = atRim 4 ∨ x = .inl 4)
      (by decide +kernel)
      (fun j => j = cap 2 ∨ j = rim 3 ∨ j = cap 0 ∨ j = rim 4 ∨ j = cap 4) ?_
    rintro _ (rfl|rfl|rfl|rfl|rfl)
    exacts [.inl rfl,.inr (.inl rfl),.inr (.inr (.inl rfl)),.inr (.inr (.inr (.inl rfl))),
      .inr (.inr (.inr (.inr rfl)))]
  · intro j e
    refine near (i := 4) (by decide) e (fun x =>
      x = .inl 3 ∨ x = atRim 5 ∨ x = .inl 0 ∨ x = atRim 4 ∨ x = atRim 6)
      (by decide +kernel)
      (fun j => j = cap 3 ∨ j = rim 5 ∨ j = cap 0 ∨ j = rim 4 ∨ j = rim 6) ?_
    rintro _ (rfl|rfl|rfl|rfl|rfl)
    exacts [.inl rfl,.inr (.inl rfl),.inr (.inr (.inl rfl)),.inr (.inr (.inr (.inl rfl))),
      .inr (.inr (.inr (.inr rfl)))]
  · intro j e
    refine near (i := 0) (by decide) e (fun x => x = .inl 1 ∨ x = .inl 2 ∨ x = .inl 3 ∨
      x = .inl 4 ∨ x = atRim 0 ∨ x = atRim 6 ∨ x = atRim 7) (by decide +kernel)
      (fun j => j ∈ sites [fstCol,sndCol] ∨ j = rim 0 ∨ j = rim 6 ∨ j = rim 7) ?_
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      simp [base,cap,rim,row,sites,fstCol,sndCol]
  · simp [cap,fstCol,sndCol,sites]
  · simp [cap,fstCol,sndCol,sites]
  intro j u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl <;> exact ⟨on _,on _⟩

private theorem local_edge (x y : Mark) (e : edge x y)
    (l : level (base (n := n) x) = 0) (r : level (base (n := n) y) = 0) :
    (graph n).Adj (base x) (base y) := by
  have eq (z : Mark) : mark (base (n := n) z) = z := by cases z <;> rfl
  exact ⟨by rwa [eq,eq],by rw [l,r]; decide,by rw [l,r]; decide⟩

theorem fringe (n : ℕ) :
    Frame (graph n) (cap 0) (rim 0) (rim 1) fstCol [sndCol] (rim 6) (rim 7) := by
  have near (x y : Fin 7) (u : edge (.inl x) (.inl y))
      (lo : x < 5) (up : y < 5) : (graph n).Adj (cap x) (cap y) :=
    local_edge _ _ u (by simp [base,cap,level,lo]) (by simp [base,cap,level,up])
  have out (x : Fin 7) (y : Fin 8) (u : edge (atRim y) (.inl x)) (lo : x < 5) :
      (graph n).Adj (rim y) (cap x) :=
    local_edge _ _ u rfl (by simp [base,cap,level,lo])
  have link (x y : Fin 8) (u : edge (atRim x) (atRim y)) : (graph n).Adj (rim x) (rim y) :=
    local_edge _ _ u rfl rfl
  have ext (x y : Fin 8) (u : edge (atRim x) (atRim y)) : (outside n).Adj (rim x) (rim y) :=
    ⟨by rw [deleted]; exact Bool.false_ne_true, by rw [deleted]; exact Bool.false_ne_true,
      link _ _ u⟩
  refine ⟨outlets n,.next ?_ ?_ ?_ ?_ ?_ ?_ (.next ?_ ?_ ?_ ?_ ?_ ?_ (.stop ?_ ?_)),
    link 0 1 (by decide),.cons (ext 1 2 (by decide)) (ext 2 3 (by decide))
      (.cons (ext 3 4 (by decide)) (ext 4 5 (by decide)) .nil),
    link 0 7 (by decide),link 6 7 (by decide)⟩
  exacts [out 1 0 (by decide) (by decide),out 1 1 (by decide) (by decide),
    out 1 2 (by decide) (by decide),near 1 2 (by decide) (by decide) (by decide),
    out 2 2 (by decide) (by decide),out 2 3 (by decide) (by decide),
    near 2 3 (by decide) (by decide) (by decide),out 3 3 (by decide) (by decide),
    out 3 4 (by decide) (by decide),near 3 4 (by decide) (by decide) (by decide),
    out 4 4 (by decide) (by decide),out 4 5 (by decide) (by decide),
    (out 4 6 (by decide) (by decide)).symm,link 5 6 (by decide)]
end

end
end FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Tower
