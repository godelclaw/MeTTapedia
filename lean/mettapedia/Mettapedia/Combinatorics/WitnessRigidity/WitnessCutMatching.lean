import Mettapedia.Combinatorics.WitnessRigidity.SkipEdgeInduced
import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutAnchor

/-!
# Complementary choices of crossing endpoints form a fooling set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge
open scoped Classical

noncomputable section

variable {I X J K Y T : Type*} {U : Finset I} {A P : Bits I → Prop}
variable {f : X → Bits I} {w : ℕ} {R : Bits I → Y → Prop} {F : K → Finset Y}

variable {G : I → I → Prop} {H : Finset (I × I)}
variable {d : Y} {k : K} {yes : K → Prop}

def endpoint (p : I × I) (b : Bool) := if b then p.1 else p.2

theorem incident_endpoint (p : I × I) (b : Bool) : Incident p (endpoint p b) := by
  cases b <;> simp [Incident,endpoint]

def pick (H : Finset (I × I)) (x : Bits ↥H) (i : I) :=
  decide (∃ p : ↥H, endpoint p.val (x p) = i)

theorem legal_pick (hi : Induced G H) (hn : ∀ i, ¬ G i i) (x : Bits ↥H) :
    Legal G (pick H x) := by
  intro i j hg hi' hj
  obtain ⟨p,hp⟩ := of_decide_eq_true hi'
  obtain ⟨q,hq⟩ := of_decide_eq_true hj
  subst i
  subst j
  have he : p = q := Subtype.ext (hi.isolated p.property q.property
    (incident_endpoint _ _) (incident_endpoint _ _) hg)
  subst p
  exact hn _ hg

def Crossing (U : Finset I) (H : Finset (I × I)) :=
  ∀ p ∈ H, p.1 ∈ U ∧ p.2 ∉ U

theorem cross_pick (hi : Induced G H) (hu : Crossing U H) {x z : Bits ↥H}
    (h : Legal G (splice U (pick H x) (pick H z))) (p : ↥H) :
    x p = true → z p = true := by
  intro hx
  by_contra hz
  obtain ⟨hl,hr⟩ := hu p.val p.property
  apply h (hi.arc p.val p.property)
  · rw [splice,ite_eq_left hl]
    exact decide_eq_true ⟨p,by simp [endpoint,hx]⟩
  rw [splice,ite_eq_right hr]
  exact decide_eq_true ⟨p,by simp [endpoint,hz]⟩

theorem matching (hi : Induced G H) (hn : ∀ i, ¬ G i i) (hu : Crossing U H) :
    Fooling U (Legal G) (pick H) where
  good := legal_pick hi hn
  separate x z h1 h2 := by
    funext p
    have hl := cross_pick hi hu h1 p
    have hr := cross_pick hi hu h2 p
    cases hx : x p <;> cases hz : z p <;> simp_all

theorem matching_view (hi : Induced G H) (hn : ∀ i, ¬ G i i)
    (hu : Crossing U H) (hv : View U (Legal G) (Legal G) w) : 2^H.card ≤ w := by
  simpa [Bits] using (matching hi hn hu).bound hv

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
