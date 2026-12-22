import MettapediaFourColor.LocalTwinMap
import MettapediaFourColor.LocalPairRigidity

/-!
# Two exchanges are necessary and sufficient on an embedded pair

The two starting matchings meet at 6--17. Each complement consists of two
cycles with nine possible marks between them. Each mark determines its
partner uniquely. None of those partners finishes immediately. Every
change of mark admits a finish after just one more change of partner.

The entries below use little-endian fields. Two bits select a neighbour,
one bit records a side, five bits give a height and six bits name a
vertex of a detour. The graph and witnesses are reproduced in twin_cut.py.
-/
namespace FourColor.Augment.Local.TwinCut
open SimpleGraph Slots Belt Partner Mettapedia.GraphTheory.FourColor
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

abbrev Side := Fin 2
abbrev Row := Fin 9
abbrev Exit := Fin 8

private def startCode : Side → ℕ :=
  ![0x6156a688145014a02a8a2a226,
    0x5988010556a896256016056990]

private def sides : Side → ℕ :=
  ![0x1ffff,
    0xc02ffe287fff]

private def heights : Side → ℕ :=
  ![0x6b16c5a9cd798e550883314e97220f846282246110403114c4420e20802539864,
    0x528e9424e832505314e4519683a4a6611a320861104031158452dae080237b9e2]

private def first : Side → Row → V :=
  ![![0x6, 0x7, 0x8, 0xa, 0xb, 0xd, 0xe, 0xf, 0x10],
    ![0x6, 0x5, 0xc, 0x13, 0x15, 0x1d, 0x1f, 0x24, 0x2f]]

private def last : Side → Row → V :=
  ![![0x11, 0x13, 0x19, 0x1b, 0x1e, 0x21, 0x22, 0x12, 0x24],
    ![0x11, 0xf, 0x10, 0x14, 0x17, 0x2b, 0x2c, 0x25, 0x30]]

private def moveCode : Side → Row → ℕ :=
  ![![0x5988010556a896256016056990,
      0x5988010556a896242941588449,
      0xa180948556a0a090a816061990,
      0x586a0112281a16255416241849,
      0x598801122a8896255541894590,
      0xa062948550126890a949054590,
      0xa062948508126890a822581849,
      0xa0629492281268908896054590,
      0xa062948028126890aa01581849],
    ![0x6156a688145014a02a8a2a226,
      0x6656a60281269429601581849,
      0xa012949a8145009808aaa28425,
      0xa012949a814500995568a21226,
      0x6656a60281268140a81588449,
      0x6652860281a48980a81588449,
      0x660a860289548980a81588449,
      0x6656a6508126942956058124a,
      0xa1955692a145014a1549a28425]]

private def splitCode : Side → Row → ℕ :=
  ![![0xc02ffe287fff,
      0xa0685eb,
      0xc0fe005ff3ff,
      0x790fc1d27e7f,
      0xa000f0e,
      0x7822407a0630e,
      0x240007a14,
      0xfff3fffa1ff3f,
      0x87d0ff807fe7f],
    ![0x1ffff,
      0xe2f803ffa05eb,
      0x7e1c,
      0x7c23f41a97f9f,
      0xff8fffe7fffff,
      0x1d07ffe07ffff,
      0x400fd801fe3f,
      0xe2fd27fffffff,
      0xc03f40017e1c]]

private def left : Side → Exit → V :=
  ![![0x11, 0x9, 0x13, 0x19, 0x9, 0xa, 0x16, 0x17],
    ![0x30, 0x1, 0x16, 0x29, 0x11, 0x19, 0x30, 0x1]]

private def right : Side → Exit → V :=
  ![![0x14, 0xb, 0x14, 0x1a, 0xb, 0xb, 0x18, 0x28],
    ![0x32, 0x3, 0x18, 0x31, 0x14, 0x1b, 0x32, 0x3]]

private def finishCode : Side → Exit → ℕ :=
  ![![0xa012949a8012209088aa261116,
      0x581a0168801a160602a824a24a,
      0xa180948556a548996141596116,
      0xa062948555651490a816241849,
      0x19956260a5651606029424a24a,
      0x4608096856a8814a029452a226,
      0x4608096856a894155601581849,
      0x199520658148828a15688286a0],
    ![0x4208149a56a880980896068590,
      0x5988010556a896256141596116,
      0x46680960289894140a81588449,
      0xa412891a814501695568a21226,
      0x5988560556a0a160a816061990,
      0xa185568556226942a016056990,
      0x4208149a56a880980896068590,
      0x466809650898941540a2596116]]

private def length : Side → Exit → ℕ :=
  ![![0x5, 0x7, 0x7, 0xb, 0x7, 0x9, 0x7, 0x7],
    ![0x7, 0x5, 0x7, 0xb, 0xb, 0xb, 0x7, 0x5]]

private def walkCode : Side → Exit → ℕ :=
  ![![0x5169e6491,
      0x2ca0c1004089,
      0x51148f1461d3,
      0x69dae8ab3b6c7dc6d9,
      0x2ca0c1004089,
      0x2de81f71d6996ca,
      0x629ab3cb19d6,
      0xa2aa719d6617],
    ![0xcb3aa8aedb30,
      0xca6d9201,
      0x629ab3cb19d6,
      0xc679923c5191516629,
      0x516629c679a440f491,
      0x6dc76bb73aa85d5699,
      0xcb3aa8aedb30,
      0xca6d9201]]

def initial (b : Side) := select (startCode b)
def field (b : Side) := matching (initial b)
def other (b : Side) (u : Row) := select (moveCode b u)
def nextField (b : Side) (u : Row) := matching (other b u)
private def tag (b : Side) (i : V) := (sides b).testBit i.val
private def depth (b : Side) (i : V) := ((heights b) >>> (5*i.val)) % 32
private def blockedBit (b : Side) (u : Row) (i : V) := (splitCode b u).testBit i.val

theorem valid (b : Side) : Valid graph (initial b) := by
  revert b
  unfold Valid graph
  decide +kernel

theorem input : Partner graph (field 0) (field 1) 6 17 := by
  apply (valid 0).pair (valid 1)
  · decide +kernel
  decide +kernel

private theorem constant (b : Side) :
    ∀ i j, (graph \ field b).Adj i j → tag b i = tag b j := by
  apply cover.flat (valid b)
  revert b
  decide +kernel

theorem twoCycles (b : Side) : TwoCycles graph (field b) 6 17 := by
  have apart : ∀ c, tag c 6 ≠ tag c 17 := by decide +kernel
  have descent : ∀ c i, i = 6 ∨ i = 17 ∨ ∃ k, slot i k ≠ initial c i ∧
      depth c (slot i k) < depth c i := by decide +kernel
  refine ⟨fun h => apart b (agrees_off (constant b) h),fun i => ?_⟩
  induction i using WellFounded.induction (measure (depth b)).wf with
  | _ i ih =>
    rcases descent b i with rfl|rfl|⟨k,off,lt⟩
    · exact .inl (.refl _)
    · exact .inr (.refl _)
    have e : (graph \ field b).Adj i (slot i k) := ⟨⟨k,rfl⟩,fun h => off h.1.symm⟩
    exact (ih _ lt).imp (·.trans e.symm.reachable) (·.trans e.symm.reachable)

private theorem paired (b : Side) (u : Row) :
    Partner graph (field b) (nextField b u) (first b u) (last b u) := by
  have legal : ∀ c v, Valid graph (other c v) := by unfold Valid graph; decide +kernel
  have atEdge : ∀ c v, initial c (first c v) = last c v := by decide +kernel
  have agree : ∀ c v i, initial c i = other c v i ↔ i = first c v ∨ i = last c v := by
    decide +kernel
  exact (valid b).pair (legal b u) (atEdge b u) (agree b u)

private theorem complete (b : Side) (i j : V) (l : Link graph (field b) 6 17 i j) :
    ∃ u, s(i,j) = s(first b u,last b u) := by
  have all : ∀ c v, tag c v ≠ tag c (initial c v) →
      ∃ u, v = first c u ∧ initial c v = last c u ∨ v = last c u ∧ initial c v = first c u := by
    decide +kernel
  have apart : ∀ c, tag c 6 ≠ tag c 17 := by decide +kernel
  have diff : tag b i ≠ tag b j := by
    intro same
    apply apart b
    rcases l.2 with ⟨e,f⟩|⟨e,f⟩
    · exact (agrees_off (constant b) e).trans (same.trans (agrees_off (constant b) f).symm)
    exact (agrees_off (constant b) e).trans (same.symm.trans (agrees_off (constant b) f).symm)
  rw [← l.1.1] at diff ⊢
  obtain ⟨u,h⟩ := all b i diff
  exact ⟨u,Sym2.eq_iff.mpr h⟩

private theorem blocked (b : Side) (u : Row) :
    ¬(graph \ nextField b u).Reachable (first b u) (last b u) := by
  have spare : ∀ c v i t, slot i t ≠ other c v i →
      blockedBit c v i = blockedBit c v (slot i t) := by decide +kernel
  have apart : ∀ c v, blockedBit c v (first c v) ≠ blockedBit c v (last c v) := by decide +kernel
  have validOther : Valid graph (other b u) := by
    intro i
    obtain ⟨j,e⟩ := (paired b u).second.hit i
    rw [e.1]
    exact ⟨(paired b u).second.sub e,e.2.1⟩
  exact fun h => apart b u (agrees_off (cover.flat validOther (spare b u)) h)

private def change (e : Exit) : Row := ⟨e.val+1,by omega⟩
private def finish (b : Side) (e : Exit) := select (finishCode b e)
private def walk (b : Side) (e : Exit) (i : ℕ) : V :=
  ⟨((walkCode b e >>> (6*i)) % 64) % 52,Nat.mod_lt _ (by decide)⟩

private theorem next_pair (b : Side) (e : Exit) :
    Partner graph (nextField b (change e)) (matching (finish b e)) (left b e) (right b e) := by
  have v : ∀ c i, Valid graph (finish c i) := by unfold Valid graph; decide +kernel
  have given : ∀ c i, other c (change i) (left c i) = right c i := by decide +kernel
  have shared : ∀ c i j, other c (change i) j = finish c i j ↔
      j = left c i ∨ j = right c i := by decide +kernel
  have a : Valid graph (other b (change e)) := by
    intro i
    obtain ⟨j,h⟩ := (paired b (change e)).second.hit i
    rw [h.1]
    exact ⟨(paired b (change e)).second.sub h,h.2.1⟩
  exact a.pair (v b e) (given b e) (shared b e)

private theorem detour (b : Side) (e : Exit) :
    (graph \ matching (finish b e)).Reachable (left b e) (right b e) := by
  have ends : ∀ c i, walk c i 0 = left c i ∧ walk c i (length c i) = right c i ∧
      length c i ≤ 11 := by decide +kernel
  have step : ∀ c i (k : Fin 11), k.val < length c i →
      (∃ t, slot (walk c i k.val) t = walk c i (k.val+1)) ∧
        finish c i (walk c i k.val) ≠ walk c i (k.val+1) := by decide +kernel
  have partialPath (k : ℕ) (bound : k ≤ length b e) :
      (graph \ matching (finish b e)).Reachable (walk b e 0) (walk b e k) := by
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      have d := step b e ⟨k,lt_of_lt_of_le bound (ends b e).2.2⟩ bound
      exact (ih (Nat.le_of_succ_le bound)).trans (SimpleGraph.Adj.reachable
        (show (graph \ matching (finish b e)).Adj (walk b e k) (walk b e (k+1)) from
          ⟨d.1,fun t => d.2 t.1⟩))
  rw [← (ends b e).1,← (ends b e).2.1]
  exact partialPath _ le_rfl

theorem finish_after_change (b : Side) (e : Exit) : Success graph (nextField b (change e)) :=
  ⟨_,_,_,next_pair b e,.step (next_pair b e) (.here (detour b e))⟩

private theorem start (b : Side) : Partner graph (field b) (nextField b 0) 6 17 := by
  have pos : ∀ c, first c 0 = 6 ∧ last c 0 = 17 := by decide +kernel
  rw [← (pos b).1,← (pos b).2]
  exact paired b 0

/-- All sixteen nonstationary first choices work, once another
exchange is allowed. No direct exchange works. -/
theorem exact_two (b : Side) : NeedsTwo graph (field b) 6 17 := by
  apply (twoCycles b).two geometry (start b) (paired b) (complete b) (blocked b)
  intro u away
  have exit : ∀ c v, (first c v = 6 ∧ last c v = 17) ∨ ∃ e, v = change e := by
    decide +kernel
  rcases exit b u with a|⟨e,rfl⟩
  · exact (away (Sym2.eq_iff.mpr (.inl a))).elim
  exact finish_after_change b e

/-- Holding the mark fixed permits just the original two matchings
even for sequences of unbounded length. -/
theorem fixed {K : SimpleGraph V} (h : Pinned graph 6 17 (field 0) K) :
    K = field 0 ∨ K = field 1 :=
  TwoCycles.pinned geometry input (twoCycles 0) (twoCycles 1) h

theorem colourable : TaitColorable graph :=
  (finish_after_change 0 0).colour geometry

/-- Count actual unordered sites, including the original mark. -/
theorem nine (b : Side) : size (marks graph (field b)) = 9 := by
  classical
  have inj : ∀ c (u v : Row),
      (first c u = first c v ∧ last c u = last c v ∨
       first c u = last c v ∧ last c u = first c v) → u = v := by decide +kernel
  have h : (Finset.univ : Finset Row).card = size (marks graph (field b)) := by
    unfold size
    apply Finset.card_bij (fun u _ => s(first b u,last b u))
    · intro u _
      exact mem_edgeFinset.mpr (show Site graph (field b) (first b u) (last b u)
        from ⟨_,paired b u⟩)
    · intro u _ v _ e
      exact inj b u v (Sym2.eq_iff.mp e)
    · rintro ⟨i,j⟩ h
      obtain ⟨_,q⟩ : Site graph (field b) i j := mem_edgeFinset.mp h
      obtain ⟨u,e⟩ := complete b i j ((start b).link (twoCycles b).1 q)
      exact ⟨u,Finset.mem_univ _,e.symm⟩
  rw [← h]
  simp [Row]

theorem fixed_unfinished {K : SimpleGraph V} (h : Pinned graph 6 17 (field 0) K) :
    ¬Success graph K := by
  rcases fixed h with rfl|rfl
  · exact (exact_two 0).1
  exact (exact_two 1).1

end FourColor.Augment.Local.TwinCut
