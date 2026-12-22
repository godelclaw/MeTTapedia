import MettapediaFourColor.LocalPartnerCode

/-!
# A nine-sided obstruction and a five-sided exit

The graph is the dual of the 28-vertex triangulation in site_orbit.py.
Start with the plantri-derived seed of local_clock.py and flip three
diagonals. The new faces at the marked edge 37--38 are a nonagon and
a pentagon. LocalNonagonMap certifies the embedding, and
LocalNonagonChoice handles all exchanges on that face. Here we verify
the indicated cycles and arbitrary sequences at a fixed mark.

The input uses little-endian fields in vertex order. Neighbours and
distances use six bits. A slot in a neighbour triple or a component
label uses two bits. A column of the certificate supplies one value
per matching, in cyclic order. The generator is independent of the
proof of closure.
-/

namespace FourColor.Augment.Local.Nonagon
open SimpleGraph Mettapedia.GraphTheory.FourColor Slots

abbrev V := Fin 52
abbrev Row := Fin 6

private def columns : Fin 3 → ℕ :=
  ![0xa6fa24aed82a75c9d85d242284e35e2ca6da6552165544d11cf18c10c243245085181001080001,
    0xb31c2ebaf8ebb27a29a568a39247df81b71d7596976185d351148f40d38e28b2c7207203103102,
    0xcb3cb1cb0bb3beccf1aa59b0b658ed860aea79c6e89e66965665254a28507de3594d128f309185]

private def mates : Row → ℕ :=
  ![0x68948294142428a00aa26a016,
    0x592295a81a1594155541894949,
    0xa055426a8142414a00aa26a016,
    0x468a15a8182828155541894949,
    0x1855482a8142428a00aa26a016,
    0xa120a2681a1594155541894949]

private def roots : Row → V :=
  ![0x27,
    0x17,
    0x19,
    0x17,
    0x19,
    0x23]

private def labels : Row → ℕ :=
  ![0xa8022a90000001555400000000,
    0xaaa95a92800556955440015505,
    0x6aa99550022aa9555400000000,
    0xa8000a90000016955440015505,
    0xaaaaaa90022aa9555400000000,
    0x6aa95552800555555440015505]

private def depths : Row → ℕ :=
  ![0xc40c31443821810420000023c140d44c1c82c92820c11031010810861c545020e34c3c31092ca,
    0xc40c41461cb2ca0820400051811061472892482010011c21810c10820c21871471441830c4105,
    0x1461c61451061071031c00020c11031420c20410021811431010810861c518720928b2031092ca,
    0xc40ca30b1cd34c08204000920110614828b2482010011c21810c10820c21871471441830c4105,
    0x1c61c61451081092482800020c11031420c20410020c11031010810861c518720928b2031092ca,
    0x3440c20c204c2ca38e2c000100110614728924820d3011c21810c10820c21871471441830c4105]

private def parents : Row → ℕ :=
  ![0x50609100a89924646644490661,
    0x2294000261a001222aa6102294,
    0x5022400689410206644985a61,
    0x10608001a18181222aa6102294,
    0x85022640689410646644985a61,
    0x4445088121a001a22aa6102294]

private def exits : Row → ℕ :=
  ![0x592295901a1595608a81894949,
    0x689480564a2428a215452a0a6,
    0x688281018282aa08a81894949,
    0x1920a8056695828a215452a0a6,
    0x468a1590182829608a81894949,
    0x689480564a2428a215452a0a6]

private def second : Row → ℕ :=
  ![0xa054226a81482815542a241610,
    0xa054226a81482815542a241610,
    0xa055426a81425415542a241610,
    0xa055426a81425415542a241610,
    0xa055426a81425415542a241610,
    0xa054226a81482815542a241610]

private def third : Row → ℕ :=
  ![0x689480564a2428a215452a0a6,
    0x592295901a1595608a81894949,
    0x592295856695814a215452a0a6,
    0x468a1590182829608a81894949,
    0x1920a8056695828a215452a0a6,
    0x592295901a1595608a81894949]

def slot (i : V) (t : Fin 3) : V :=
  ⟨((columns t >>> (6*i.val)) % 64) % 52, Nat.mod_lt _ (by decide)⟩

def select (a : ℕ) (i : V) : V :=
  slot i ⟨((a >>> (2*i.val)) % 4) % 3, Nat.mod_lt _ (by decide)⟩

def graph : SimpleGraph V where
  Adj i j := ∃ k, slot i k = j
  symm := by
    have r : ∀ i k, ∃ t, slot (slot i k) t = i := by decide +kernel
    constructor
    rintro i j ⟨k,rfl⟩
    exact r i k
  loopless := by
    have r : ∀ i k, slot i k ≠ i := by decide +kernel
    constructor
    rintro i ⟨k,h⟩
    exact r i k h

theorem cover : Covers graph slot := fun ⦃_ _⦄ h => h

def mate (b : Row) := select (mates b)
def field (b : Row) := matching (mate b)
def left (b : Row) := b + 5
def right (b : Row) := b + 1
def tag (b : Row) (i : V) := (labels b >>> (2*i.val)) % 4
def depth (b : Row) (i : V) := (depths b >>> (6*i.val)) % 64
def parent (b : Row) := select (parents b)

def arc : Fin 9 → V := ![37,34,36,48,49,40,24,22,38]
def side : Fin 5 → V := ![37,16,15,18,38]

theorem cycles :
    Function.Injective arc ∧ (∀ i, graph.Adj (arc i) (arc (i+1))) ∧
    Function.Injective side ∧ ∀ i, graph.Adj (side i) (side (i+1)) := by
  unfold Function.Injective graph
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem valid (b : Row) : Valid graph (mate b) := by
  revert b
  unfold Valid graph
  decide +kernel

theorem adjacent (b t : Row) (near : t = left b ∨ t = right b) :
    Partner graph (field b) (field t) 37 38 := by
  apply (valid b).pair (valid t)
  · exact (show ∀ u, mate u 37 = 38 by decide +kernel) b
  have check : ∀ u v, (v = left u ∨ v = right u) →
      ∀ i, mate u i = mate v i ↔ i = 37 ∨ i = 38 := by decide +kernel
  exact check b t near

theorem forced (b t : Row) (near : t = left b ∨ t = right b) :
    Scan slot (mate b) (mate t) 37 38 (roots b) (depth b) (parent b) := by
  revert b t
  unfold Scan
  decide +kernel

theorem only {b : Row} {K : SimpleGraph V} (k : Partner graph (field b) K 37 38) :
    K = field (left b) ∨ K = field (right b) := by
  have root : ∀ u, roots u ≠ 37 ∧ roots u ≠ 38 := by decide +kernel
  have both : ∀ u t, slot (roots u) t ≠ mate u (roots u) →
      slot (roots u) t = mate (left u) (roots u) ∨
      slot (roots u) t = mate (right u) (roots u) := by decide +kernel
  rcases cover.seed (valid b) k (root b).1 (root b).2 (both b) with h|h
  · have l : left b = left b ∨ left b = right b := .inl rfl
    exact .inl ((forced b _ l).forces cover (valid b) (valid _) (adjacent b _ l) k h)
  have r : right b = left b ∨ right b = right b := .inr rfl
  exact .inr ((forced b _ r).forces cover (valid b) (valid _) (adjacent b _ r) k h)

theorem constant (b : Row) :
    ∀ i j, (graph \ field b).Adj i j → tag b i = tag b j := by
  apply cover.flat (valid b)
  revert b
  decide +kernel

/-- Neither completion nor a new mark on the other eight edges is
reachable by any number of changes at the mark 37--38. -/
theorem closed {b : Row} {K : SimpleGraph V} (w : Pinned graph 37 38 (field b) K) :
    ¬ (graph \ K).Reachable 37 38 ∧
      ∀ i : Fin 8, ¬Site graph K (arc i.castSucc) (arc i.succ) := by
  have all : ∃ t, K = field t := by
    refine w.closed (C := fun H => ∃ t, H = field t) ?_ ⟨b,rfl⟩
    rintro _ _ ⟨i,rfl⟩ p
    rcases only p with l|r
    · exact ⟨_,l⟩
    exact ⟨_,r⟩
  obtain ⟨t,rfl⟩ := all
  have sep : ∀ u, tag u 37 ≠ tag u 38 := by decide +kernel
  have miss : ∀ u (i : Fin 8),
      ¬ (tag u 37 = tag u (arc i.castSucc) ∧ tag u 38 = tag u (arc i.succ) ∨
         tag u 37 = tag u (arc i.succ) ∧ tag u 38 = tag u (arc i.castSucc)) := by decide +kernel
  exact ⟨fun h => sep t (agrees_off (constant t) h),
    fun i => excludes_site (adjacent t (left t) (.inl rfl)) (constant t) (sep t) (miss t i)⟩

def palette (b : Row) : Fin 3 → V → V :=
  ![select (exits b),select (second b),select (third b)]

def nextTip (b : Row) : V := if b.val % 2 = 0 then 18 else 16

theorem proper : ∀ b k, Valid graph (palette b k) := by
  unfold Valid graph
  decide +kernel

/-- Keeping the entire matching and pivoting through the pentagon
admits a partner that is already one class of a complete colouring. -/
theorem other_side (b : Row) :
    Partner graph (field b) (matching (palette b 0)) 15 (nextTip b) ∧
      (∀ k, Full graph (matching (palette b k))) ∧
      (∀ i j, graph.Adj i j → ∃ k, (matching (palette b k)).Adj i j) ∧
      TaitColorable graph := by
  have mark : ∀ u, mate u 15 = nextTip u := by decide +kernel
  have share : ∀ u i, mate u i = palette u 0 i ↔ i = 15 ∨ i = nextTip u := by decide +kernel
  have use : ∀ u i t, ∃ k, palette u k i = slot i t := by decide +kernel
  refine ⟨(valid b).pair (proper b 0) (mark b) (share b),
    fun k => (proper b k).full,?_,cover.colour (palette b) (proper b) (use b)⟩
  intro i j e
  obtain ⟨t,rfl⟩ := cover e
  obtain ⟨k,d⟩ := use b i t
  exact ⟨k,d ▸ (proper b k).chosen i⟩

end FourColor.Augment.Local.Nonagon
