import MettapediaFourColor.IndependentThreeColourExtension
import Mathlib.Tactic

/-!
# Colour a cyclic row of centres and its private neighbours

Choose a cycle of length divisible by three. Outside the cycle, a vertex
is private if it touches just one centre. Discard the shared vertices when
they form an independent set. Transport private edges to the owners. If
they span at most two steps, one periodic field on the cycle suffices,
with a uniform change of phase on private vertices.
-/
namespace FourColor.ContactBelt
open SimpleGraph

noncomputable section

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

inductive Site (n : ℕ) where
  | centre (i : Fin n)
  | tip (i : Fin n)
  | shared
  deriving DecidableEq

def forward (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ i.val + 2 = j.val ∨
  i.val + 1 = j.val + n ∨ i.val + 2 = j.val + n

instance (i j : Fin n) : Decidable (forward i j) := by unfold forward; infer_instance

/-- All edge tests concern positions. The same index must be used at
every occurrence of a private vertex. -/
def allowed : Site n → Site n → Prop
  | .shared, .shared => False
  | .shared, _ | _, .shared => True
  | .centre i, .centre j | .tip i, .tip j => forward i j ∨ forward j i
  | .centre i, .tip j | .tip i, .centre j => i = j

instance (x y : Site n) : Decidable (allowed x y) := by
  cases x <;> cases y <;> simp only [allowed] <;> infer_instance

structure Frame (G : SimpleGraph V) (n : ℕ) where
  period : 3 ∣ n
  ring : Fin n → V
  site : V → Site n
  centres : ∀ i, site (ring i) = .centre i
  exact_centres : ∀ v i, site v = .centre i → v = ring i
  cycle : ∀ i j, i.val + 1 = j.val ∨ i.val + 1 = j.val + n → G.Adj (ring i) (ring j)
  attached : ∀ v i, site v = .tip i → G.Adj v (ring i)
  shared : ∀ v, site v = .shared →
    ∃ i j, i ≠ j ∧ G.Adj v (ring i) ∧ G.Adj v (ring j)
  loss : ∃ v, site v = .shared
  edges : ∀ x y, G.Adj x y → allowed (site x) (site y)

variable (P : Frame G n)

def removed : Set V := {v | P.site v = .shared}

/-- One colour per centre. Private edges constrain both owners together. -/
def Compatible (f : Fin n → Fin 3) := ∀ i j, forward i j → f i ≠ f j

def phase (i : Fin n) : Fin 3 := ⟨i.val % 3,by omega⟩

theorem periodic (period : 3 ∣ n) : Compatible (phase (n := n)) := by
  intro i j h e
  have eq := congrArg Fin.val e
  simp only [phase] at eq
  unfold forward at h
  omega

def tint (f : Fin n → Fin 3) : Site n → Fin 3
  | .centre i => f i
  | .tip i => f i + 1
  | .shared => 0

theorem valid (f : Fin n → Fin 3) (ok : Compatible f) (x y : Site n)
    (hx : x ≠ .shared) (hy : y ≠ .shared) (edge : allowed x y) :
    tint f x ≠ tint f y := by
  have move : ∀ c : Fin 3, c ≠ c + 1 := by decide
  cases x <;> cases y <;> simp only [allowed,tint] at * <;> try contradiction
  · exact edge.elim (ok _ _) (fun h => (ok _ _ h).symm)
  · subst_vars; exact move _
  · subst_vars; exact (move _).symm
  · intro eq
    exact edge.elim (fun h => ok _ _ h (add_right_cancel eq))
      (fun h => ok _ _ h (add_right_cancel eq.symm))

/-- Keep only the pairs of roles actually joined by an edge. A single
assignment to roles gives a joint field on every occurrence. -/
def Touch {A : Type} (G : SimpleGraph V) (role : V → A) (a b : A) :=
  ∃ x y, G.Adj x y ∧ role x = a ∧ role y = b

theorem on_roles {A B : Type} (G : SimpleGraph V) (role : V → A) (name : A → B) :
    (∀ x y, G.Adj x y → name (role x) ≠ name (role y)) ↔
      ∀ a b, Touch G role a b → name a ≠ name b := by
  constructor
  · rintro h _ _ ⟨x,y,e,rfl,rfl⟩
    exact h x y e
  · exact fun h x y e => h _ _ ⟨x,y,e,rfl,rfl⟩

def role (s : Site n) : Fin 4 :=
  if s = .shared then 3 else (tint phase s).castSucc

theorem proper_roles (x y : V) (edge : G.Adj x y) :
    role (P.site x) ≠ role (P.site y) := by
  have ok := P.edges x y edge
  have last : ∀ i : Fin 3, i.castSucc ≠ (3 : Fin 4) := by decide
  unfold role
  split_ifs with a b b
  · rw [a,b] at ok
    exact False.elim ok
  · exact (last _).symm
  · exact last _
  · exact fun eq => valid phase (periodic P.period) _ _ a b ok (Fin.castSucc_injective _ eq)

theorem palette_iff {B : Type} (name : Fin 4 → B)
    (used : ∀ a b, a ≠ b → Touch G (role ∘ P.site) a b) :
    (∀ x y, G.Adj x y → name (role (P.site x)) ≠ name (role (P.site y))) ↔
      Function.Injective name := by
  constructor
  · intro h a b eq
    by_contra ne
    exact (on_roles G (role ∘ P.site) name).mp h a b (used a b ne) eq
  · exact fun h x y e eq => proper_roles P x y e (h eq)

theorem independent : ∀ u ∈ removed P, ∀ v ∈ removed P, ¬ G.Adj u v := by
  intro u hu v hv e
  have h := P.edges u v e
  change P.site u = .shared at hu
  change P.site v = .shared at hv
  rw [hu,hv] at h
  exact h

def retained (f : Fin n → Fin 3) (ok : Compatible f) :
    (G.induce (removed P)ᶜ).Coloring (Fin 3) :=
  .mk (fun v => tint f (P.site v.val)) (by
    intro x y e
    exact valid f ok _ _ x.property y.property (P.edges x y e))

theorem lift (C : (G.induce (removed P)ᶜ).Coloring (Fin 3)) :
    ∃ full : G.Coloring (Fin 4), (∀ v : ↥((removed P)ᶜ), full v.val = (C v).castSucc) ∧
      ∀ v ∈ removed P, full v = 3 :=
  ⟨_, IndependentThreeColourExtension.whole_witness G _ (independent P) C⟩

include P in
theorem colourable : G.Colorable 4 := by
  obtain ⟨full,_⟩ := lift P (retained P phase (periodic P.period))
  exact ⟨full⟩

theorem strict_darts [Finite V] : Nat.card (G.induce (removed P)ᶜ).Dart < Nat.card G.Dart := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let embed (d : (G.induce (removed P)ᶜ).Dart) : G.Dart := ⟨(d.fst.val,d.snd.val),d.adj⟩
  simp only [Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective embed
  · intro a b same
    exact SimpleGraph.Dart.ext a b
      (Prod.ext (Subtype.ext (congrArg (fun d : G.Dart => d.fst) same))
        (Subtype.ext (congrArg (fun d : G.Dart => d.snd) same)))
  · intro all
    obtain ⟨v,hv⟩ := P.loss
    obtain ⟨i,_,_,e,_⟩ := P.shared v hv
    obtain ⟨d,h⟩ := all ⟨(v,P.ring i),e⟩
    have same : d.fst.val = v := congrArg (fun q : G.Dart => q.fst) h
    exact d.fst.property (by change P.site d.fst.val = .shared; rwa [same])

end
end FourColor.ContactBelt
