import MettapediaFourColor.FiveRingTransport
import MettapediaFourColor.FiveRingConstruction

/-!
# Boolean proofs of conservation and six-band routing

For conservation a marked triple is rotated to column zero and the
pairing is named 0. For routing the 40 positions are numbered separately
in each of six layers. A missing target would give a closed set of
positions containing the seeds and omitting at least one exit.
-/
namespace FourColor.FiveRingCodes
open FiveCylinder FiveBandPalette FiveRingReturn

def anchor : Bans := each fun x : Colour => each fun y : Colour =>
  each fun z : Colour => if x = z ∧ pair x y = 0 then []
    else [[((0,0),x),((0,1),y),((0,2),z)]]

def loss : Bans := each fun i : Column => each fun x : Colour => each fun y : Colour =>
  if pair x y = 0 then [[((1,i),x),((1,i+1),y),((1,i+1+1),x)]] else []

def changePair : Bans := band 0 1 ++ anchor ++ loss

theorem anchor_iff (F : Field) : legal F anchor ↔
    F (0,0) = F (0,2) ∧ pair (F (0,0)) (F (0,1)) = 0 := by
  simp only [anchor,allIndices]
  constructor
  · intro h
    by_contra off
    have e := h (F (0,0)) (F (0,1)) (F (0,2))
    simp [off] at e
  · intro h x y z
    split
    · simp [legal]
    · rename_i off
      simp only [single,reject_cons,reject_nil,or_false]
      by_contra! e
      exact off (by rw [← e.1,← e.2.1,← e.2.2]; exact h)

theorem loss_iff (F : Field) : legal F loss ↔ ¬Mark 0 (atRow F 1) := by
  simp only [loss,allIndices]
  constructor
  · rintro h ⟨i,e,p⟩
    have bad := h i (atRow F 1 i) (atRow F 1 (i+1))
    rw [ite_eq_left p] at bad
    simp only [single,reject_cons,reject_nil,or_false] at bad
    exact bad.elim (fun ne => ne rfl) (fun u => u.elim (fun ne => ne rfl) (fun ne => ne e.symm))
  · intro h i x y
    split
    · rename_i p
      simp only [single,reject_cons,reject_nil,or_false]
      by_contra! e
      exact h ⟨i,e.1.trans e.2.2.symm,by simp only [atRow,e.1,e.2.1,p]⟩
    · simp [legal]

theorem refute_change : Refuted changePair := by
  rw [Refuted,exact_encoding]
  rintro ⟨F,ok⟩
  change legal F changePair at ok
  simp only [changePair,both,anchor_iff,loss_iff,adjacent] at ok
  exact ok.2 (conserved ok.1.1 ⟨0,ok.1.2⟩)

def flag (i : ℕ) (p : Position) := 1 + 40*i + target.idxOf p

def seeds (t : Bool) : CNF := (moves t).map fun v => [(flag 0 v,true)]
def links (i : ℕ) : CNF := target.flatMap fun p =>
  (options p).map fun q => [(flag i p,false),(flag (i+1) q,true)]
def missingExit : Clause := target.map fun p => (flag 5 p,false)
def routingFault (t : Bool) := seeds t ++ (List.range 5).flatMap links ++ [missingExit]

theorem closed_moves : (∀ t, moves t ⊆ target) ∧ (∀ p ∈ target, options p ⊆ target) :=
  by decide +kernel

theorem flag_bounds : ∀ i j, i ∈ List.range 6 → j ∈ List.range 6 → ∀ p ∈ target, ∀ q ∈ target,
    1 ≤ flag i p ∧ flag i p ≤ 240 ∧ (flag i p = flag j q ↔ i = j ∧ p = q) := by
  intro i j hi hj p hp q hq
  have sep : ∀ u ∈ target, ∀ v ∈ target,
      target.idxOf u < 40 ∧ (target.idxOf u = target.idxOf v ↔ u = v) := by decide +kernel
  obtain ⟨pmax,eq⟩ := sep p hp q hq
  have qmax := (sep q hq q hq).1
  simp only [List.mem_range] at hi hj
  unfold flag
  rw [← eq]
  omega

theorem refute_routing (t : Bool) : ¬∃ val, models val (routingFault t) := by
  rintro ⟨val,ok⟩
  rw [routingFault,together,together] at ok
  have fired (i : ℕ) (le : i ≤ 5) {p : Position} (mem : p ∈ reach t i) :
      p ∈ target ∧ val (flag i p) := by
    induction i generalizing p with
    | zero =>
      have start : p ∈ moves t := mem
      refine ⟨closed_moves.1 t start,?_⟩
      have rule := ok.1.1 _ (List.mem_map.mpr ⟨_,start,rfl⟩)
      simpa using rule
    | succ i ih =>
      rw [reach,List.mem_eraseDups,List.mem_flatMap] at mem
      obtain ⟨q,hq,move⟩ := mem
      obtain ⟨inside,on⟩ := ih (by omega) hq
      refine ⟨closed_moves.2 q inside move,?_⟩
      have rule := ok.1.2 _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr le,
        List.mem_flatMap.mpr ⟨q,inside,List.mem_map.mpr ⟨p,move,rfl⟩⟩⟩)
      simpa [on] using rule
  obtain ⟨lit,entry,off⟩ := ok.2 missingExit (by simp)
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp entry
  exact Bool.false_ne_true (off.mp (fired 5 le_rfl (six t mem)).2)

def exportCNF (n : ℕ) (cnf : CNF) : String :=
  let lit (x : ℕ × Bool) := (if x.2 then "" else "-") ++ toString x.1 ++ " "
  "p cnf " ++ toString n ++ " " ++ toString cnf.length ++ "\n" ++
    String.join (cnf.map fun row => String.join (row.map lit) ++ "0\n")

end FourColor.FiveRingCodes
