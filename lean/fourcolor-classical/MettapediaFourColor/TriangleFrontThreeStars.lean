import MettapediaFourColor.TriangleFrontLocality
import MettapediaFourColor.TriangleFrontExamples

/-!
# Sharp neighbourhood count on the bent sphere

Three closed stars suffice for the fourth colour, with unique support
in the displayed region. No pair of closed stars suffices. For the lower
bound, twelve wheels funnel every candidate into four conflicting regions.
-/
namespace FourColor.TriangleFrontThreeStars
open Mettapedia.GraphTheory.FourColor TriangleFront TriangleFrontExamples

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

def closed (x : V) : Finset V := insert x (star x).toFinset

theorem mem_closed (x y : V) : y ∈ closed x ↔ y ∈ ball graph x := by
  simp only [closed,Finset.mem_insert,List.mem_toFinset]
  rfl

private def targets : List V := [3,10,28,8,5,11,12,4,7,1,9,6]

private def wheel (v : V) (i : Fin 5) : V := (star v).getD i.val v

private theorem touch {X : Finset V} (possible : Supports graph X) :
    ∀ v ∈ targets, ∃ x ∈ X, x ∈ ball graph v := by
  intro v hv
  apply pentagon_hit possible v (wheel v)
  · exact (by decide +kernel : ∀ a ∈ targets, ∀ i, graph.Adj a (wheel a i)) v hv
  · exact (by decide +kernel : ∀ a ∈ targets, ∀ i,
      graph.Adj (wheel a i) (wheel a (i + 1))) v hv

private def bad₀ : Finset V := {15,16,21,24,27,30}
private def bad₁ : Finset V := {13,18,20,22,29,31}
private def bad₂ : Finset V := {13,15,17,22,24,26}
private def bad₃ : Finset V := {14,16,18,25,27,29}

private def stop (B : Finset V) : Bool :=
  decide (B ⊆ bad₀ ∨ B ⊆ bad₁ ∨ B ⊆ bad₂ ∨ B ⊆ bad₃)

private def meets (a v : V) : Bool :=
  decide (∃ x ∈ closed v, x ∈ closed a)

/-- Put wheels with a single possible hit first. Every tested wheel still
has to be a genuine pentagon. Repetition is harmless. -/
private def order (A : Finset V) : List V :=
  targets.filter (fun v => (closed v ∩ A).card = 1) ++ targets

private theorem pairs : ∀ a b : V, a ≤ b → (∀ v ∈ targets, meets a v = true ∨ meets b v = true) →
    funnel graph stop (order (closed a ∪ closed b)) (closed a ∪ closed b) = true := by
  decide +kernel

private def t₀ : Seed graph bad₀ := ⟨![1,23,19],by decide +kernel,by decide +kernel⟩
private def t₁ : Seed graph bad₁ := ⟨![0,12,16],by decide +kernel,by decide +kernel⟩
private def t₂ : Seed graph bad₂ := ⟨![0,12,16],by decide +kernel,by decide +kernel⟩
private def t₃ : Seed graph bad₃ := ⟨![0,20,24],by decide +kernel,by decide +kernel⟩

private theorem edge (v x) (h : x ∈ star v) : graph.Adj v x := h

private theorem conflict₀ : Clash t₀ :=
  Sweep.collision t₀ star edge (scans 6) 0 28 (by decide +kernel) (by decide +kernel)
private theorem conflict₁ : Clash t₁ :=
  Sweep.collision t₁ star edge (scans 4) 26 27 (by decide +kernel) (by decide +kernel)
private theorem conflict₂ : Clash t₂ :=
  Sweep.collision t₂ star edge (scans 4) 1 19 (by decide +kernel) (by decide +kernel)
private theorem conflict₃ : Clash t₃ :=
  Sweep.collision t₃ star edge (scans 4) 1 15 (by decide +kernel) (by decide +kernel)

private theorem ordered (a b : V) (le : a ≤ b) {X : Finset V} (possible : Supports graph X) :
    ¬ X ⊆ closed a ∪ closed b := by
  intro inside
  have near (v : V) (hv : v ∈ targets) : meets a v = true ∨ meets b v = true := by
    obtain ⟨x,hx,close⟩ := touch possible v hv
    have mem := (mem_closed v x).mpr close
    rcases Finset.mem_union.mp (inside hx) with ha | hb
    · exact Or.inl (decide_eq_true ⟨x,mem,ha⟩)
    · exact Or.inr (decide_eq_true ⟨x,mem,hb⟩)
  have hit (v : V) (h : v ∈ order (closed a ∪ closed b)) : ∃ x ∈ X, x ∈ ball graph v :=
    touch possible v ((List.mem_append.mp h).elim (fun k => (List.mem_filter.mp k).1) id)
  obtain ⟨B,sub,stopB⟩ := funnel_sound stop _ _ possible inside hit (pairs a b le near)
  rw [stop,decide_eq_true_eq] at stopB
  rcases stopB with h | h | h | h
  · exact excludes t₀ conflict₀ (sub.trans h) possible.2
  · exact excludes t₁ conflict₁ (sub.trans h) possible.2
  · exact excludes t₂ conflict₂ (sub.trans h) possible.2
  · exact excludes t₃ conflict₃ (sub.trans h) possible.2

theorem no_pair (a b : V) {X : Finset V} (possible : Supports graph X) :
    ¬ X ⊆ closed a ∪ closed b := by
  rcases le_total a b with h | h
  · exact ordered a b h possible
  · rw [Finset.union_comm]
    exact ordered b a h possible

def region := closed 12 ∪ closed 20 ∪ closed 23
private def first : Finset V := {4,13,16,19,21,22,24,27}
private def second : Finset V := {13,16,19,21,22,24,27}
def finalSites : Finset V := {13,16,19,21,24,27}

private def start (A : Finset V) (out : ∀ i, (![7, 31, 15] : Fin 3 → V) i ∉ A) :
    Seed graph A where
  vertex := ![7,31,15]
  kept := out
  triangle := by decide +kernel

private def r₀ := start region (by decide +kernel)
private def r₁ := start first (by decide +kernel)
private def r₂ := start second (by decide +kernel)
private def r₃ := start finalSites (by decide +kernel)

theorem sizes : region.card = 18 ∧ first.card = 8 ∧ second.card = 7 ∧ finalSites.card = 6 :=
  by decide +kernel

theorem selected (X : Finset V) : Supports graph X ∧ X ⊆ region ↔ X = finalSites := by
  constructor
  · rintro ⟨possible,inside⟩
    have a := (Sweep.trim_iff r₀ star (scans 4) edge possible).mp inside
    rw [show Sweep.trim r₀ star (scans 4) = first by decide +kernel] at a
    have b := (Sweep.trim_iff r₁ star (scans 4) edge possible).mp a
    rw [show Sweep.trim r₁ star (scans 4) = second by decide +kernel] at b
    have c := (Sweep.trim_iff r₂ star (scans 4) edge possible).mp b
    rw [show Sweep.trim r₂ star (scans 4) = finalSites by decide +kernel] at c
    exact Sweep.unique_support r₃ star (scans 6) edge possible c (by decide +kernel)
  · rintro rfl
    have checked := Sweep.complete r₃ star edge (scans 6) (by decide +kernel) (by decide +kernel)
    exact ⟨⟨by unfold Independent; decide +kernel,retained r₃ checked.1 checked.2.1⟩,
      by decide +kernel⟩

theorem sharp :
    Localized graph (ball graph 12 ∪ ball graph 20 ∪ ball graph 23) ∧
      ∀ a b, ¬ Localized graph (ball graph a ∪ ball graph b) := by
  have eq (a : V) : ball graph a = (↑(closed a) : Set V) := Set.ext fun x => (mem_closed a x).symm
  constructor
  · obtain ⟨possible,sub⟩ := (selected finalSites).mpr rfl
    rw [eq,eq,eq,← Finset.coe_union,← Finset.coe_union,localized_iff]
    exact ⟨finalSites,possible,fun _ h => sub h⟩
  · intro a b h
    rw [eq,eq,← Finset.coe_union,localized_iff] at h
    obtain ⟨X,possible,inside⟩ := h
    exact no_pair a b possible (fun _ hx => inside hx)

end FourColor.TriangleFrontThreeStars
