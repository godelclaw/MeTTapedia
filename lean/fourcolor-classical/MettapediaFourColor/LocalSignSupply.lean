import MettapediaFourColor.LocalSignRestore

/-!
# A genuine occurrence supplies a row of the ternary space
-/
namespace FourColor.Augment.Local.Sign
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open GoertzelV24TwoDefectParity Port Port.Vertex.Tally.Triad
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (g : Geometry G) {A : Chart G} {f : Sym2 V → Trit} {i j k : V}

theorem adjacent_tint : ∀ a b c : Ink, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a + (b + c) = 0 →
    tint a + tint b + tint c = 0 ∧ tint b - tint a ≠ 0 :=
  by decide +kernel

theorem tint_triple : ∀ a : Trit, a + a + a = 0 := by decide +kernel

def fill (i j : V) (f : Sym2 V → Ink) (a : Ink) (e : Sym2 V) : Trit :=
  if e = s(i,j) then tint a else tint (f e)

variable {h : Sym2 V → Ink} {a : Ink}

omit [Fintype V] [DecidableRel G.Adj] in
theorem level (s : EqualArms G i j h a) (v w : V) (vw : G.Adj v w)
    (spot : v = i ∨ v = j) : fill i j h a s(v,w) = tint a := by
  unfold fill
  split
  · rfl
  next outside =>
    apply congrArg tint
    rcases spot with rfl|rfl
    · exact s.left w vw (fun e => outside (e ▸ rfl))
    exact s.right w vw (fun e => outside (by rw [e,Sym2.eq_swap]))

omit [Fintype V] [DecidableRel G.Adj] in
theorem off (s : EqualArms G i j h a) {v w : V} (vw : G.Adj v w)
    (away : ¬ (v = i ∨ v = j)) :
    fill i j h a s(v,w) = tint (h s(v,w)) ∧ h s(v,w) ≠ 0 := by
  have n : s(v,w) ≠ s(i,j) := by
    intro e
    rcases Sym2.eq_iff.mp e with h|h
    · exact away (.inl h.1)
    exact away (.inr h.1)
  exact ⟨ite_eq_right n,mt (s.zero _ _ vw).mp n⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem extend (s : EqualArms G i j h a) : Balanced G (fill i j h a) := by
  intro v x y z vx vy vz xy xz yz
  by_cases spot : v = i ∨ v = j
  · rw [level s _ _ vx spot,level s _ _ vy spot,level s _ _ vz spot]
    exact tint_triple _
  rw [(off s vx spot).1,(off s vy spot).1,(off s vz spot).1]
  exact (adjacent_tint _ _ _ (off s vx spot).2 (off s vy spot).2 (off s vz spot).2
    (s.sum _ _ _ _ vx vy vz xy xz yz)).1

include g in
theorem exposed (A : Chart G) (s : EqualArms G i j h a) :
    only (A.row (fill i j h a)) i j := by
  intro v
  unfold Chart.row
  constructor
  · intro eq
    by_contra outside
    obtain ⟨l,la,lb,m⟩ := last_neighbor g (A.left v) (A.right v) (A.ne v)
    have vl := (m l).mpr (.inr (.inl rfl))
    obtain ⟨x,n⟩ := off s (A.left v) outside
    obtain ⟨y,k⟩ := off s (A.right v) outside
    rw [y,x] at eq
    exact (adjacent_tint _ _ _ n k (off s vl outside).2
        (s.sum _ _ _ _ (A.left v) (A.right v) vl (A.ne v) la.symm lb.symm)).2 eq
  intro spot
  rw [level s _ _ (A.right v) spot,level s _ _ (A.left v) spot,sub_self]

omit [DecidableEq V] in
include g in
theorem supply (A : Chart G) (nt : ¬ TaitColorable G) (s : Single G i j h) :
    ∃ z, A.image z ∧ only z i j := by
  classical
  obtain ⟨k,b,r⟩ := s.equalize g nt
  exact ⟨_,⟨_,extend r,rfl⟩,exposed g A r⟩

end
end FourColor.Augment.Local.Sign
