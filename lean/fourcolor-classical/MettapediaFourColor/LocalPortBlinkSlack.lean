import MettapediaFourColor.LocalPortBlinkStart
import MettapediaFourColor.LocalPortSixSlack

/-!
# Losing the alternating word fixes the two flanks
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Blink
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x y u v : W} {p q : W → Ink}
  {a b c d t : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)} {i : Fin 5}
variable {n : ℕ} {r : W → Ink}
variable {w : Fin 5 → W}
open Port.Dual.Moment
variable [G.LocallyFinite] {R : Data G} {h : W} {b6 : Fin 6 → W}
open RimWord Triangle
variable {v7 : Fin 7 → W} {P : (W → Ink) → Prop}

/-- The two relevant bits of the equality signature. -/
theorem stripe (s : Word 6) (e : Six.signature s = Six.signatures 5) :
    s 2 = s 4 ∧ s 3 = s 5 := by
  change (if s 0 = s 2 then 2 else 0) + (if s 0 = s 3 then 4 else 0) +
    (if s 0 = s 4 then 8 else 0) + (if s 1 = s 3 then 64 else 0) +
    (if s 1 = s 4 then 128 else 0) + (if s 1 = s 5 then 256 else 0) +
    (if s 2 = s 4 then 1024 else 0) + (if s 2 = s 5 then 2048 else 0) +
    (if s 3 = s 5 then 8192 else 0) = (9216:ℕ) at e
  have bound (i j : Fin 6) (n : ℕ) : (if s i = s j then n else 0) ≤ n := by
    split <;> omega
  have B := bound 0 2 2
  have C := bound 0 3 4
  have D := bound 0 4 8
  have E := bound 1 3 64
  have F := bound 1 4 128
  have T := bound 1 5 256
  have L := bound 2 4 1024
  have M := bound 2 5 2048
  have Q : s 3 = s 5 := by by_contra v; rw [ite_eq_right v] at e; omega
  rw [ite_eq_left Q] at e
  refine ⟨?_,Q⟩
  by_contra v
  rw [ite_eq_right v] at e
  by_cases a : s 2 = s 5
  · rw [ite_eq_left a] at e; omega
  rw [ite_eq_right a] at e
  omega


/-- Assignments at isolated centres keep their names. The split into
two populations is nonnegative, with no primitivity assumption. -/
structure SplitCounts (G : SimpleGraph W) [Fintype W] [DecidableEq W]
    (x y h : W) (v7 : Fin 7 → W) (P : (W → Ink) → Prop) (a c : ℤ) : Prop where
  left : 0 ≤ a
  right : 0 ≤ c
  rim : Six.frequency (Moment.slice (holeAt G h) P) (Moment.Triangle.third x y v7) =
    Six.counts a 0 c c a
  size : ((Moment.slice (holeAt G h) P).card : ℤ) = 10 * (a + c)
  pair : 4 * Moment.count P G x y = 3 * (a + c)
  x0 : 4 * Moment.count P G h x = 3 * (a + c)
  y1 : 4 * Moment.count P G h y = 3 * (a + c)
  j2 : 4 * Moment.count P G h (v7 4) = 3 * (2 * a + c)
  k3 : 4 * Moment.count P G h (v7 5) = 6 * c
  l4 : 4 * Moment.count P G h (v7 6) = 6 * a
  m5 : 4 * Moment.count P G h (v7 0) = 3 * (a + 2 * c)

variable (geo : WheelGeometricDomain.Data R) (f : Moment.Triangle.Rows R x y h v7)
  (d₀ : Divides (holeAt G x) (Moment.Triangle.first y h v7))
  (d₁ : Divides (holeAt G y) (Moment.Triangle.second h x v7))

variable (d₂ : Divides (holeAt G h) (Moment.Triangle.third x y v7))
  [Fintype W] [DecidableEq W] (st : Stable (erase G (Moment.Triangle.inside x y h)) P)
  (no : ∀ q, P q → ¬ Vertex.Proper G q)
include geo f d₀ d₁ d₂ st no

/-- No disk hypothesis on the three vertices together. -/
theorem populations : ∃ a c, SplitCounts G x y h v7 P a c := by
  let z := Moment.Triangle.third x y v7
  let S := Moment.slice (erase G (· = h)) P
  have hs := st.larger (Moment.Triangle.alone (G := G)
    (show Moment.Triangle.inside x y h h from .inr (.inr rfl)))
  have cl : Moment.Closed (holeAt G h) S := hs.closed
  have rim (p) (hp : p ∈ S) : RimWord.Proper (p ∘ z) :=
    fun i => cl.good p hp ⟨(f.c.spoke i).symm.ne,(f.c.spoke _).symm.ne,
      f.c.edge geo.triangular i⟩
  have all (p) (hp : p ∈ S) : Moment.Full (p ∘ z) :=
    f.c.full hs no (Finset.mem_filter.mp hp).2.2 (cl.good p hp)
  have zero : Six.frequency S z 5 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply ite_eq_right
    intro e
    obtain ⟨a,b⟩ := stripe (p ∘ z) e
    exact stalled geo f d₀ d₁ st no (Finset.mem_filter.mp hp).2.2 (cl.good p hp) a b
  obtain ⟨a,b,c,d,e,ha,_,hc,_,_,sum,size,eq⟩ := Six.distribution d₂ cl rim all
  have read : Moment.openings S z = Six.values a b c d e := by
    rw [Six.read_openings rim all,eq,Six.load_eq]
  have drop : Six.frequency S z 5 = b := by rw [eq];rfl
  have form (i) : 4 * Moment.count P G h (z i) = Six.values a b c d e i :=
    (f.c.opening_count hs i).symm.trans (congrFun read i)
  have x0 : 4 * Moment.count P G h x = 3 * (b+c+e) := form 0
  have y1 : 4 * Moment.count P G h y = 3 * (a+b+d) := form 1
  have j2 : 4 * Moment.count P G h (v7 4) = 3 * (a+c+e) := form 2
  have m5 : 4 * Moment.count P G h (v7 0) = 3 * (a+c+d) := form 5
  have xs := st.larger (Moment.Triangle.alone (G := G)
    (show Moment.Triangle.inside x y h x from .inl rfl))
  have ys := st.larger (Moment.Triangle.alone (G := G)
    (show Moment.Triangle.inside x y h y from .inr (.inl rfl)))
  have L : Moment.count P G x y = Moment.count P G x h :=
    f.a.five_counts geo.triangular d₀ xs no
  have K : Moment.count P G y h = Moment.count P G y x :=
    f.b'.five_counts geo.triangular d₁ ys no
  rw [Moment.symmetric _ _ x h] at L
  rw [Moment.symmetric _ _ y h,Moment.symmetric _ _ y x] at K
  have k3 : 4 * Moment.count P G h (v7 5) = 3 * (b+c+d) := form 3
  have l4 : 4 * Moment.count P G h (v7 6) = 3 * (a+b+e) := form 4
  have b0 : b = 0 := by omega
  have dc : d = c := by omega
  have ea : e = a := by omega
  refine ⟨a,c,ha,hc,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [b0,dc,ea] at eq
    exact eq
  · change (S.card : ℤ) = 10 * (a + c)
    omega
  all_goals omega

theorem twice_flanks :
    2 * Moment.count P G h (v7 4) = 2 * Moment.count P G x y + Moment.count P G h (v7 6) ∧
    2 * Moment.count P G h (v7 0) = 2 * Moment.count P G x y + Moment.count P G h (v7 5) := by
  obtain ⟨a,c,-,-,-,-,t,-,-,j,k,l,m⟩ := populations geo f d₀ d₁ d₂ st no
  constructor <;> omega

theorem flank_total :
    Moment.count P G h (v7 0) + Moment.count P G h (v7 4) = 3 * Moment.count P G x y := by
  obtain ⟨a,c,-,-,-,-,t,-,-,j,-,-,m⟩ := populations geo f d₀ d₁ d₂ st no
  omega

end
end FourColor.Augment.Local.Port.Vertex.Tally.Blink
