import MettapediaFourColor.LocalPortResidueMasks

/-!
# A pentagon and a hexagon with different repair behaviour

All edges are in the triangulation. The only gap is 19–27, with
tips 20 and 25. For each possible outside class the first list in
a row gives an upper bound on the sites that may keep the name.
Each tuple (x,y,i,j) identifies x and y across the edge ij.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
namespace Diamonds
noncomputable section
set_option backward.isDefEq.respectTransparency false

def net : Edges :=
  [(0,1),(0,2),(0,3),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(2,5),(2,7),(2,10),(3,4),(3,6),
  (3,8),(3,9),(4,5),(4,9),(4,11),(5,10),(5,11),(5,20),(6,7),(6,8),(6,12),(7,10),(7,12),
  (7,13),(8,9),(8,12),(8,14),(8,15),(8,16),(8,17),(9,11),(9,14),(9,18),(10,13),(10,20),
  (11,18),(11,19),(11,20),(12,13),(12,16),(13,16),(13,20),(13,21),(14,15),(14,18),
  (14,22),(14,23),(15,17),(15,23),(15,24),(16,17),(16,21),(17,21),(17,24),(18,19),
  (18,22),(18,25),(19,20),(19,25),(19,27),(20,21),(20,27),(21,24),(21,27),(22,23),
  (22,25),(22,26),(23,24),(23,26),(24,26),(24,27),(25,26),(25,27),(26,27)]

def code : ℕ → Ink
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (0,1)
  | _ => (1,1)

def atGap (i : ℕ) :=
  code (([1,0,3,2,3,2,0,2,1,0,1,1,3,0,3,2,2,0,2,0,3,1,1,0,3,3,2,0] : List ℕ)[i]?.getD 0)
def afterMove (i : ℕ) :=
  code (([1,2,0,3,0,3,0,2,1,2,1,1,3,0,3,2,2,0,0,3,2,3,1,0,1,2,3,0] : List ℕ)[i]?.getD 0)

def five : List ℕ := [19,11,18,20,25,27]
def six : List ℕ := [27,19,20,21,24,25,26]

def checks0 : List (List ℕ × List Move) :=
  [([1,6,9,13,17,19,23],
    [(5,7,2,10),(0,10,2,5),(4,20,5,11),(3,5,0,4),(3,16,8,12),(11,21,3,4),
     (18,26,22,25),(24,27,11,18)]),
   ([1,6,9,13,17,23,25],
    [(5,7,2,10),(5,19,11,20),(5,21,20,27),(5,8,12,16),(5,22,14,18),(26,27,5,24)]),
   ([1,6,9,13,17,23,27],
    [(5,7,2,10),(0,10,2,5),(4,20,5,11),(3,5,0,4),(3,19,4,11),(4,18,3,11),(14,25,4,22),
     (3,16,8,12),(3,15,8,14),(4,24,3,21),(14,22,4,26)])]

def checks1 : List (List ℕ × List Move) :=
  [([0,8,10,11,21,22],
    [(3,5,1,4),(2,4,1,3),(6,13,7,12),(7,16,6,12),(15,26,23,24),(17,27,15,24),
     (15,19,17,25),(9,15,14,18),(2,20,3,9),(7,9,2,17),(2,7,3,6)]),
   ([0,8,10,19,21,22],
    [(3,5,1,4),(9,11,3,4)])]

def checks2 : List (List ℕ × List Move) :=
  [([3,5,7,15,16,18,26],
    [(20,25,19,27),(11,27,19,20),(20,24,11,21),(14,20,22,23),(9,17,8,14),(11,14,9,21)]),
   ([3,5,7,15,16,19,26],
    [(8,18,9,14),(11,14,8,9),(11,25,8,22),(8,23,11,22),(8,21,17,24),(20,27,8,11)])]

def checks3 : List (List ℕ × List Move) :=
  [([2,4,12,14,19,24],
    [(1,6,0,3),(1,9,3,8),(1,20,5,11),(10,13,1,7)]),
   ([2,4,12,14,20,24,25],
    [(1,6,0,3),(3,7,0,1),(1,9,3,8),(15,16,8,17),(8,21,15,17),(1,13,3,8),(8,10,1,3),
     (8,11,1,5),(15,18,1,8),(15,27,8,19),(22,23,15,26)])]

theorem exhaust (a : Ink) : ∃ ss : List (List ℕ × List Move),
    covers net five atGap a (ss.map Prod.fst) ∧ cuts net ss := by
  rcases (show ∀ x : Ink, x = code 0 ∨ x = code 1 ∨ x = code 2 ∨ x = code 3 by
    decide +kernel) a with rfl|rfl|rfl|rfl
  · exact ⟨checks0,by decide +kernel,by decide +kernel⟩
  · exact ⟨checks1,by decide +kernel,by decide +kernel⟩
  · exact ⟨checks2,by decide +kernel,by decide +kernel⟩
  · exact ⟨checks3,by decide +kernel,by decide +kernel⟩

def onNet (q : ℕ → Ink) := ∀ i j, (i,j) ∈ net → q i ≠ q j

theorem limits : ∀ l ∈ net, l.1 < 28 ∧ l.2 < 28 := by
  have t : net.all (fun e => decide (e.1 < 28 ∧ e.2 < 28)) := by decide +kernel
  exact fun l u => of_decide_eq_true (List.all_eq_true.mp t l u)

theorem pentagon (q : ℕ → Ink) (h : onNet q) (a b : Ink) :
    ¬ ∀ i, i < 28 → i ∉ five → (q i = b ↔ atGap i = a) := by
  intro agree
  obtain ⟨ss,c,t⟩ := exhaust a
  let extend (i : ℕ) := if i < 28 then q i else atGap i + a + b
  have proper : good net extend := by
    rintro ⟨i,j⟩ l
    obtain ⟨x,y⟩ := limits _ l
    change i < 28 at x
    change j < 28 at y
    change extend i ≠ extend j
    rw [show extend i = q i from ite_eq_left x, show extend j = q j from ite_eq_left y]
    exact h _ _ l
  apply no_class (b := b) c t proper
  intro i e
  unfold extend
  split
  · exact agree _ ‹_› e
  rw [← ink_zero (atGap i) a,add_eq_right]

theorem hexagon :
    onNet afterMove ∧ ∀ i, i < 28 → i ∉ six → (afterMove i = code 1 ↔ atGap i = code 1) := by
  constructor
  · have check : net.all (fun l => decide (afterMove l.1 ≠ afterMove l.2)) := by
      decide +kernel
    exact fun i j l => of_decide_eq_true (List.all_eq_true.mp check _ l)
  have check : ∀ i : Fin 28, i.val ∉ six →
      (afterMove i.val = code 1 ↔ atGap i.val = code 1) := by decide +kernel
  exact fun i t => check ⟨i,t⟩

theorem gap : (19,27) ∈ net ∧ atGap 20 = atGap 25 ∧
    ∀ i j, (i,j) ∈ net → (atGap i = atGap j ↔ i = 19 ∧ j = 27) := by
  have check : net.all (fun l =>
      decide (atGap l.1 = atGap l.2 ↔ l.1 = 19 ∧ l.2 = 27)) := by decide +kernel
  exact ⟨by decide +kernel,by decide +kernel,
    fun i j l => of_decide_eq_true (List.all_eq_true.mp check _ l)⟩

theorem regions : ∀ i : Fin 28,
    (i.val ∈ five ↔ i.val = 19 ∨ has net i.val 19) ∧
    (i.val ∈ six ↔ i.val = 27 ∨ has net i.val 27) := by decide +kernel

theorem displaced : ∀ i : Fin 28, afterMove i.val = code 1 ↔
    i.val = 24 ∨ (atGap i.val = code 1 ∧ i.val ≠ 21) := by decide +kernel

end
end Diamonds
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
