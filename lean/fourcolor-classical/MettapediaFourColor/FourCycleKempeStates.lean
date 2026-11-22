import MettapediaFourColor.KempeChromogramMatching
import MettapediaFourColor.KempeBoundarySplit

/-!
# Three joint boundary states at a separating four-cycle

Two diagonal fillings give two boundary alternatives. If both expose the
four-distinct-colour state, one noncrossing Kempe component supplies a
three-colour state as well. Each side therefore supports at least two of
three complete trace types, and the two sides have a common trace.
The predicates retain their complete colouring witnesses. Geometric
boundary closure and independent colouring of both diagonal fillings are
separate inputs, not consequences of this interface law.

Chromogram matching and the component switch are the structural
Gonthier/Emery Kempe results. No configuration certificate is used.
-/
namespace FourColor.FourCycleKempeStates

open Color KempeBoundarySplit KempeMatchingChromogram

inductive State
  | first | second | distinct
  deriving DecidableEq

def word : State → Color → Color → List Color
  | .first,a,b => [a,a,b,b]
  | .second,a,b => [a,b,b,a]
  | .distinct,a,b => [a,b,a,b]

def Supports (P : List Color → Prop) (s : State) : Prop := P (word s c1 c2)

private theorem palette : ∀ a b : Color, a ≠ 0 → b ≠ 0 → a ≠ b →
    ∃ g : EdgePerm, g a = c1 ∧ g b = c2 := by decide +kernel

theorem canonical {P : List Color → Prop} (closed : KempeClosed P) (s : State)
    (a b : Color) (first : a ≠ 0) (second : b ≠ 0) (different : a ≠ b)
    (member : P (word s a b)) : Supports P s := by
  obtain ⟨g,atA,atB⟩ := palette a b first second different
  have mapped := (closed _ member).1 g
  cases s <;> simpa only [Supports,word,List.map_cons,List.map_nil,atA,atB] using mapped

theorem adjacent_partner (mate : Fin 4 → Fin 4) (inv : Function.Involutive mate)
    (planar : Noncrossing mate) (free : ∀ i, mate i ≠ i) :
    mate 1 = 0 ∨ mate 1 = 2 := by
  have oneNotOne : (mate 1).val ≠ 1 := fun same => free 1 (Fin.ext same)
  have oneNotThree : (mate 1).val ≠ 3 := by
    intro value
    have atThree : mate 1 = 3 := Fin.ext value
    have back : mate 3 = 1 := by simpa only [atThree] using inv 1
    have zeroNotZero : (mate 0).val ≠ 0 := fun same => free 0 (Fin.ext same)
    have zeroNotOne : (mate 0).val ≠ 1 := by
      intro same
      have zero : mate 0 = 1 := Fin.ext same
      have impossible := inv 0
      rw [zero,atThree] at impossible
      exact (by decide : (3 : Fin 4) ≠ 0) impossible
    have zeroNotThree : (mate 0).val ≠ 3 := by
      intro same
      have zero : mate 0 = 3 := Fin.ext same
      have impossible := inv 0
      rw [zero,back] at impossible
      exact (by decide : (1 : Fin 4) ≠ 0) impossible
    have atTwo : mate 0 = 2 := Fin.ext (by have := (mate 0).isLt; omega)
    have impossible := planar 0 1
    norm_num [atTwo,atThree] at impossible
  have choices : (mate 1).val = 0 ∨ (mate 1).val = 2 := by
    have := (mate 1).isLt
    omega
  exact choices.elim (fun same => Or.inl (Fin.ext same)) (fun same => Or.inr (Fin.ext same))

theorem escape_distinct {P : List Color → Prop} (closed : KempeClosed P)
    (member : Supports P .distinct) : Supports P .first ∨ Supports P .second := by
  let c : Fin 4 → Color := ![c2,c3,c2,c3]
  have retained : P (List.ofFn c) := by
    have reading : List.ofFn c = [c2,c3,c2,c3] := by decide +kernel
    rw [reading]
    simpa only [Supports,word,List.map_cons,List.map_nil,EdgePerm.apply] using
      (closed _ member).1 EdgePerm.e231
  obtain ⟨_,gram,matched,all⟩ := closed _ retained
  obtain ⟨mate,inv,planar,fixed,exchange⟩ := KempeChromogramMatching.recover c gram matched
  have free (i : Fin 4) : mate i ≠ i := by
    intro equal
    have bad := (fixed i).mp equal
    fin_cases i <;> simp [c] at bad
  have switched := all _ (exchange 1 (by decide : c 1 ≠ c1))
  rcases adjacent_partner mate inv planar free with first | second
  · right
    rw [first] at switched
    have reading : List.ofFn (KempeIntervalRepair.switch c 1 0) = word .second c3 c2 :=
      by decide +kernel
    rw [reading] at switched
    exact canonical closed .second c3 c2 (by decide) (by decide) (by decide) switched
  · left
    rw [second] at switched
    have reading : List.ofFn (KempeIntervalRepair.switch c 1 2) = word .first c2 c3 :=
      by decide +kernel
    rw [reading] at switched
    exact canonical closed .first c2 c3 (by decide) (by decide) (by decide) switched

theorem two_states {P : List Color → Prop} (closed : KempeClosed P)
    (first : Supports P .first ∨ Supports P .distinct)
    (second : Supports P .second ∨ Supports P .distinct) :
    ∃ s t : State, s ≠ t ∧ Supports P s ∧ Supports P t := by
  rcases first with a | c
  · rcases second with b | c
    · exact ⟨.first,.second,by decide,a,b⟩
    · exact ⟨.first,.distinct,by decide,a,c⟩
  · rcases second with b | _
    · exact ⟨.distinct,.second,by decide,c,b⟩
    · rcases escape_distinct closed c with a | b
      · exact ⟨.distinct,.first,by decide,c,a⟩
      · exact ⟨.distinct,.second,by decide,c,b⟩

theorem common_state {P Q : List Color → Prop} (left : KempeClosed P) (right : KempeClosed Q)
    (leftFirst : Supports P .first ∨ Supports P .distinct)
    (leftSecond : Supports P .second ∨ Supports P .distinct)
    (rightFirst : Supports Q .first ∨ Supports Q .distinct)
    (rightSecond : Supports Q .second ∨ Supports Q .distinct) :
    ∃ s : State, P (word s c1 c2) ∧ Q (word s c1 c2) := by
  obtain ⟨a,b,ab,atA,atB⟩ := two_states left leftFirst leftSecond
  obtain ⟨c,d,cd,atC,atD⟩ := two_states right rightFirst rightSecond
  have overlap : a = c ∨ a = d ∨ b = c ∨ b = d := by
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all
  rcases overlap with same | same | same | same
  · exact ⟨a,atA,same ▸ atC⟩
  · exact ⟨a,atA,same ▸ atD⟩
  · exact ⟨b,atB,same ▸ atC⟩
  · exact ⟨b,atB,same ▸ atD⟩

end FourColor.FourCycleKempeStates
