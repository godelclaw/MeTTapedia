import MettapediaFourColor.LocalPortBlinkEscape

/-!
# The frequency and position of the conflict colour in a closed class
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

def lit (G : SimpleGraph W) (x y : W) (S : Finset (W → Ink)) (u : W) :=
  (defect G x y S).filter fun p => p u = p x

theorem lit_iff : p ∈ lit G x y S u ↔ p ∈ defect G x y S ∧ p u = p x :=
  Finset.mem_filter

theorem Toggles.half (h : Toggles G x y S) (e : Sight G x y u) :
    2 * (lit G x y S u).card = (defect G x y S).card := by
  obtain ⟨f,inj,hf⟩ := h
  let L := lit G x y S u
  let B := (defect G x y S).filter fun p => p u ≠ p x
  have a : L.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn f ?_ (inj.mono (fun _ m => (lit_iff.mp m).1))
    intro p hp
    obtain ⟨m,n⟩ := lit_iff.mp hp
    obtain ⟨q,_,_,k⟩ := hf _ m
    exact Finset.mem_filter.mpr ⟨q,fun t => (k _ e).mp t n⟩
  have b : B.card ≤ L.card := by
    refine Finset.card_le_card_of_injOn f ?_ (inj.mono (fun _ m => (Finset.mem_filter.mp m).1))
    intro p hp
    obtain ⟨m,n⟩ := Finset.mem_filter.mp hp
    obtain ⟨q,_,_,k⟩ := hf _ m
    exact lit_iff.mpr ⟨q,(k _ e).mpr n⟩
  have add : L.card + B.card = (defect G x y S).card :=
    Finset.card_filter_add_card_filter_not (s := defect G x y S) (fun p => p u = p x)
  change 2 * L.card = _
  omega

structure DualTurn (G : SimpleGraph W) (x y : W) (S : Finset (W → Ink)) : Prop where
  left : Toggles G x y S
  right : Toggles G y x S
  no : ∀ p ∈ S, ¬ Vertex.Proper G p

theorem DualTurn.fair (h : DualTurn G x y S) (e : View G x y u) :
    2 * (lit G x y S u).card = (defect G x y S).card := by
  rcases e with e|e
  · exact h.left.half e
  have he : lit G x y S u = lit G y x S u := by
    ext p
    rw [lit_iff,lit_iff,← reverse_defect]
    exact and_congr_right (fun k => by rw [same_name h.no k])
  rw [he,reverse_defect]
  exact h.right.half e

theorem DualTurn.alternate (h : DualTurn G x y S)
    (m : View G x y u) (n : View G x y v) (a : G.Adj u v)
    (hp : p ∈ defect G x y S) : p u = p x ↔ p v ≠ p x := by
  have off : ∀ {w}, View G x y w → w ≠ x := by
    intro w e
    by_contra r
    subst w
    have b : lit G x y S x = defect G x y S := by
      ext q; simp only [lit_iff,and_true]
    have d := h.fair e
    rw [b] at d
    have j := Finset.card_pos.mpr ⟨_,hp⟩
    omega
  let A := lit G x y S u
  let B := lit G x y S v
  have dis : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro q r s
    obtain ⟨t,i⟩ := lit_iff.mp r
    exact (member_defect.mp t).2.1 ⟨off m,off n,a⟩ (i.trans (lit_iff.mp s).2.symm)
  have both : A ∪ B = defect G x y S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · exact Finset.union_subset (fun _ k => (lit_iff.mp k).1) (fun _ k => (lit_iff.mp k).1)
    rw [Finset.card_union_of_disjoint dis]
    have l := h.fair m
    have r := h.fair n
    unfold A B
    omega
  have q : p ∈ A ∪ B := by rw [both]; exact hp
  exact ⟨fun i j => Finset.disjoint_left.mp dis (lit_iff.mpr ⟨hp,i⟩) (lit_iff.mpr ⟨hp,j⟩),
    fun j => (lit_iff.mp ((Finset.mem_union.mp q).resolve_right (fun k => j (lit_iff.mp k).2))).2⟩

/-! ## Permuting every field with the same defective edge -/

variable {n : ℕ} {r : W → Ink}
variable {w : Fin 5 → W}

variable [Finite W]

omit [Finite W] in
theorem blocked (cl : Coupled S (holeAt G x)) (no : ∀ p ∈ S, ¬ Vertex.Proper G p)
    (hp : p ∈ keep (holeAt G x) S) : ¬ Finish G x n p := by
  intro t
  obtain ⟨q,e,a⟩ := t.place (Binary.Restore.mem.mp hp).2
  exact no q (Binary.Restore.mem.mp (along cl hp e)).1 a

theorem toggle (xy : G.Adj x y) (l : Disk G x z) (cl : Coupled S (holeAt G x))
    (no : ∀ p ∈ S, ¬ Vertex.Proper G p) : Toggles G x y S := by
  classical
  have move (p) (hp : p ∈ defect G x y S) : ∃ q, Lap G x z p q :=
    proceed l (member_defect.mp hp).2.1 (blocked cl no (Finset.mem_filter.mp hp).1)
  let f (p : W → Ink) :=
    if h : p ∈ defect G x y S then Classical.choose (move _ h) else p
  have e (p) (hp : p ∈ defect G x y S) : Lap G x z p (f p) := by
    unfold f
    rw [dite_eq_left hp]
    exact Classical.choose_spec (move p hp)
  refine ⟨f,?_,?_⟩
  · intro p a q b h
    exact (e p a).backwards (h.symm ▸ e q b)
  intro p h
  obtain ⟨a,b⟩ := Finset.mem_filter.mp h
  have m := e p h
  exact ⟨Finset.mem_filter.mpr ⟨along cl a m.route,stays l.toRing m.returns m.output b⟩,
    m.returns.center,fun _ t => m.returns.at_neighbour l.toRing t,
    fun _ c => m.changes l xy.ne b c⟩

theorem dual (xy : G.Adj x y) (l : Disk G x z) (r : Disk G y w)
    (cl : Moment.Closed (away2 G x y) S) (no : ∀ p ∈ S, ¬ Vertex.Proper G p) :
    DualTurn G x y S :=
  ⟨toggle xy l (Binary.Restore.closed (pair_left G x y) cl) no,
    toggle xy.symm r (Binary.Restore.closed (pair_right G x y) cl) no,no⟩

omit [Finite W] in
/-- A lock determines a two-colouring of the induced graph of all
outside tips. Every single faulty field gives its own such colouring. -/
theorem DualTurn.bits (h : DualTurn G x y S) (hp : p ∈ defect G x y S) :
    ∃ b : W → Bool, (∀ i, b i = true ↔ p i = p x) ∧
    ∀ i j, View G x y i → View G x y j → G.Adj i j → b i ≠ b j := by
  refine ⟨fun i => decide (p i = p x),fun i => decide_eq_true_iff,?_⟩
  intro i j m n ij
  have k := h.alternate m n ij hp
  by_cases e : p j = p x <;> simp [e] at k <;> simp [e,k]

end
end FourColor.Augment.Local.Port.Vertex.Tally.Blink
