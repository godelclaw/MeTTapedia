import MettapediaFourColor.TriangleFrontZone

/-!
# Locality of the fourth colour

Every pentagonal wheel needs at least one vertex of the fourth colour
in its closed star. Each such vertex excludes its neighbours from all
other choices. The recursion below intersects these requirements while
retaining the entire possible support, including any optional vertices.
-/

namespace FourColor.TriangleFront
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {X : Finset V}

theorem supports_iff : Supports G X ↔
    ∃ c : G.Coloring (Fin 4), ∀ v, v ∈ X ↔ c v = 3 := by
  constructor
  · rintro ⟨independent,⟨C⟩⟩
    let c := IndependentThreeColourExtension.reconstruct G ↑X independent C
    obtain ⟨keep,restore⟩ := IndependentThreeColourExtension.whole_witness G ↑X independent C
    refine ⟨c,fun v => ⟨restore v,?_⟩⟩
    intro eq
    by_contra off
    have same := (keep ⟨v,off⟩).symm.trans eq
    exact (Nat.ne_of_lt (C ⟨v,off⟩).isLt) (congrArg Fin.val same)
  · rintro ⟨c,h⟩
    have small (v : ↥(↑X : Set V)ᶜ) : (c v.val).val < 3 := by
      have off : c v.val ≠ 3 := fun e => v.property ((h v.val).mpr e)
      have ne : (c v.val).val ≠ 3 := fun e => off (Fin.ext e)
      omega
    refine ⟨fun x hx y hy e => c.valid e (((h x).mp hx).trans ((h y).mp hy).symm),
      ⟨.mk (fun v => ⟨(c v.val).val,small v⟩) ?_⟩⟩
    intro a b edge eq
    exact c.valid (show G.Adj a.val b.val from edge)
      (Fin.ext (congrArg (fun z : Fin 3 => z.val) eq))

/-- Locality concerns the whole fourth-colour class. It does not bound
the number of vertices touched by propagation or by a recolouring. -/
def Localized (G : SimpleGraph V) (region : Set V) : Prop :=
  ∃ c : G.Coloring (Fin 4), ∀ v, c v = 3 → v ∈ region

theorem localized_iff [Finite V] (R : Set V) :
    Localized G R ↔ ∃ X : Finset V, Supports G X ∧ (↑X : Set V) ⊆ R := by
  classical
  constructor
  · rintro ⟨c,inside⟩
    let := Fintype.ofFinite V
    let X := Finset.univ.filter (fun v => c v = 3)
    have mem (x : V) : x ∈ X ↔ c x = 3 := by simp [X]
    exact ⟨X,supports_iff.mpr ⟨c,mem⟩,fun v h => inside v ((mem v).mp h)⟩
  · rintro ⟨X,possible,inside⟩
    obtain ⟨c,mem⟩ := supports_iff.mp possible
    exact ⟨c,fun x h => inside ((mem x).mpr h)⟩

def ball (G : SimpleGraph V) (x : V) : Set V := {y | y = x ∨ G.Adj x y}

theorem pentagon_hit (possible : Supports G X) (v : V) (p : Fin 5 → V)
    (spoke : ∀ i, G.Adj v (p i)) (rim : ∀ i, G.Adj (p i) (p (i + 1))) :
    ∃ x ∈ X, x ∈ ball G v := by
  by_contra! misses
  have inside : v ∉ X := fun h => misses v h (Or.inl rfl)
  let a : ↥(↑X : Set V)ᶜ := ⟨v,inside⟩
  let q (i) : ↥(↑X : Set V)ᶜ := ⟨p i,fun h => misses _ h (Or.inr (spoke i))⟩
  obtain ⟨C⟩ := possible.2
  have eq (i : Fin 5) : C (q i) = C (q (i + 1 + 1)) :=
    TriangleColourPropagation.same_colour (Outside G X) C
      ⟨a,q (i + 1),spoke _,(spoke i).symm,rim i,(spoke _).symm,(rim _).symm⟩
  exact C.valid (show (Outside G X).Adj (q 4) (q 0) from rim 4)
    ((eq 0).trans (eq 2)).symm

variable [DecidableEq V] [DecidableRel G.Adj]

/-- At each step choose one hit and remove only its neighbours. -/
def funnel (G : SimpleGraph V) [DecidableRel G.Adj] (stop : Finset V → Bool) :
    List V → Finset V → Bool
  | [], A => stop A
  | v :: vs, A =>
    decide (∀ x ∈ A, (x = v ∨ G.Adj v x) →
      funnel G stop vs (A.filter fun y => ¬ G.Adj x y) = true)

theorem funnel_sound (stop : Finset V → Bool) (targets : List V) (A : Finset V)
    (possible : Supports G X) (inside : X ⊆ A)
    (touch : ∀ v ∈ targets, ∃ x ∈ X, x ∈ ball G v)
    (checked : funnel G stop targets A = true) :
    ∃ B, X ⊆ B ∧ stop B = true := by
  induction targets generalizing A with
  | nil => exact ⟨A,inside,checked⟩
  | cons v vs ih =>
    obtain ⟨x,hx,near⟩ := touch v (by simp)
    rw [funnel,decide_eq_true_eq] at checked
    exact ih _ (fun y hy => Finset.mem_filter.mpr ⟨inside hy,possible.1 x hx y hy⟩)
      (fun z hz => touch z (List.mem_cons_of_mem _ hz)) (checked x (inside hx) near)

end FourColor.TriangleFront
