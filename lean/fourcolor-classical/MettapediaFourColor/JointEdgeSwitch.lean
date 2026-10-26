import FourColor.Color
import Mettapedia.GraphTheory.Kempe.PairDecomposition
import Mettapedia.GraphTheory.FourColor.KempeChainCertificate
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Reconstructing joint edge exchanges

An edge labelling integrates to a vertex field precisely when its sum on
every closed walk vanishes. The statement applies to arbitrary connected
graphs, including partial patches with several holes.

For an exchange of two nonzero edge colours, integration reconstructs a
proper vertex colouring. On a finite graph the reconstructed field is in
the original physical Kempe class. Thus compatible edge exchanges retain
actual component histories, rather than just independent boundary values.

The Klein four-colour algebra is inherited from Gonthier and Werner and
Emery's Lean port. Physical component decomposition is reused below.
No configuration repair, selection or coverage theorem is assumed.
-/

namespace FourColor.JointEdgeSwitch

open Color SimpleGraph
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

variable {V : Type*} {G : SimpleGraph V}

private theorem twice (a b : Color) : a + (a + b) = b := by
  rw [← add_assoc,Color.add_self,zero_add]

/-- The complete edge sum, retaining repeated edges and vertices. -/
def integral (label : V → V → Color) {u v : V} : G.Walk u v → Color
  | .nil => 0
  | @Walk.cons _ _ u v _ _ rest => label u v + integral label rest

@[simp] theorem integral_nil (label : V → V → Color) (u : V) :
    integral label (.nil : G.Walk u u) = 0 := rfl

@[simp] theorem integral_cons (label : V → V → Color) {u v w : V}
    (edge : G.Adj u v) (rest : G.Walk v w) :
    integral label (.cons edge rest) = label u v + integral label rest := rfl

theorem integral_append (label : V → V → Color) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    integral label (p.append q) = integral label p + integral label q := by
  induction p with
  | nil => simp
  | cons edge rest ih => simp [ih,add_assoc]

theorem integral_reverse (label : V → V → Color)
    (symmetric : ∀ u v, G.Adj u v → label u v = label v u)
    {u v : V} (p : G.Walk u v) : integral label p.reverse = integral label p := by
  induction p with
  | nil => rfl
  | @cons u v w edge rest ih =>
    rw [Walk.reverse_cons,integral_append]
    simp [ih,symmetric u v edge,add_comm]

theorem integral_gradient (c : V → Color) {u v : V} (p : G.Walk u v) :
    integral (fun x y => c x + c y) p = c u + c v := by
  induction p with
  | nil => simp
  | cons edge rest ih => simp [ih,add_assoc,twice]

theorem integral_congr (a b : V → V → Color)
    (same : ∀ u v, G.Adj u v → a u v = b u v)
    {u v : V} (p : G.Walk u v) : integral a p = integral b p := by
  induction p with
  | nil => rfl
  | cons edge rest ih => simp only [integral_cons,same _ _ edge,ih]

def Closed (label : V → V → Color) : Prop :=
  ∀ u, ∀ p : G.Walk u u, integral label p = 0

theorem path_independent (label : V → V → Color)
    (symmetric : ∀ u v, G.Adj u v → label u v = label v u)
    (closed : Closed (G := G) label) {u v : V} (p q : G.Walk u v) :
    integral label p = integral label q := by
  have zero := closed u (p.append q.reverse)
  rw [integral_append,integral_reverse label symmetric] at zero
  exact Color.add_eq_zero_iff.mp zero

/-- Closed-walk sums are the exact obstruction, not just a necessary test. -/
theorem integrates_iff (connected : G.Connected) (root : V) (atRoot : Color)
    (label : V → V → Color)
    (symmetric : ∀ u v, G.Adj u v → label u v = label v u) :
    (∃ c : V → Color, c root = atRoot ∧
      ∀ u v, G.Adj u v → c u + c v = label u v) ↔ Closed (G := G) label := by
  classical
  constructor
  · rintro ⟨c,_,edges⟩ u p
    have exactness := integral_congr label (fun x y => c x + c y)
      (fun u v edge => (edges u v edge).symm) p
    rw [exactness,integral_gradient]
    simp
  · intro closed
    let route (v : V) : G.Walk root v := (connected.preconnected root v).some
    let c (v : V) := atRoot + integral label (route v)
    have initial : integral label (route root) = 0 :=
      closed root (route root)
    refine ⟨c,by simp [c,initial],?_⟩
    intro u v edge
    have step := path_independent label symmetric closed
      (route v) ((route u).concat edge)
    rw [Walk.concat_eq_append,integral_append] at step
    simp only [integral_cons,integral_nil,add_zero] at step
    change (atRoot + integral label (route u)) +
      (atRoot + integral label (route v)) = label u v
    rw [step]
    simp [add_left_comm,add_comm,twice]

/-- Fixing one vertex fixes the entire reconstructed witness. -/
theorem gradient_unique (connected : G.Connected) (root : V) (a b : V → Color)
    (initial : a root = b root)
    (edges : ∀ u v, G.Adj u v → a u + a v = b u + b v) : a = b := by
  funext v
  have eq := integral_congr (fun x y => a x + a y) (fun x y => b x + b y)
    edges (connected.preconnected root v).some
  rw [integral_gradient,integral_gradient,initial] at eq
  exact add_left_cancel eq

/-- Exchange the two edge colours different from the displacement `f`. -/
def exchanged (C : G.Coloring Color) (f : Color) (selected : V → V → Bool)
    (u v : V) : Color := C u + C v + if selected u v then f else 0

private theorem exchanged_nonzero (C : G.Coloring Color) (f : Color)
    (selected : V → V → Bool)
    (safe : ∀ u v, G.Adj u v → selected u v = true → C u + C v ≠ f)
    {u v : V} (edge : G.Adj u v) : exchanged C f selected u v ≠ 0 := by
  unfold exchanged
  split_ifs with hit
  · exact fun h => safe u v edge hit (Color.add_eq_zero_iff.mp h)
  · exact fun h => C.valid edge (Color.add_eq_zero_iff.mp (by simpa using h))

private theorem difference_along (C D : G.Coloring Color) (f : Color)
    (selected : V → V → Bool)
    (edges : ∀ u v, G.Adj u v → D u + D v = exchanged C f selected u v)
    {u v : V} (p : G.Walk u v) (start : D u + C u = 0 ∨ D u + C u = f) :
    D v + C v = 0 ∨ D v + C v = f := by
  induction p with
  | nil => exact start
  | @cons u v w edge rest ih =>
    apply ih
    have h := edges u v edge
    have step : D v + C v = D u + C u + if selected u v then f else 0 := by
      unfold exchanged at h
      have eq := congrArg (fun x => D u + C v + x) h
      simpa [add_assoc,add_left_comm,add_comm,twice] using eq
    rw [step]
    rcases start with start | start <;> simp only [start,zero_add]
    · split_ifs <;> simp
    · split_ifs <;> simp

/-- A joint exchange has an actual proper field iff every closed walk has
zero sum. This includes the cycles surrounding each hole. -/
theorem colouring_iff (connected : G.Connected) (root : V)
    (C : G.Coloring Color) (f : Color) (selected : V → V → Bool)
    (symmetric : ∀ u v, G.Adj u v → selected u v = selected v u)
    (safe : ∀ u v, G.Adj u v → selected u v = true → C u + C v ≠ f) :
    (∃ D : G.Coloring Color, D root = C root ∧
      ∀ u v, G.Adj u v → D u + D v = exchanged C f selected u v) ↔
      Closed (G := G) (exchanged C f selected) := by
  have sym : ∀ u v, G.Adj u v →
      exchanged C f selected u v = exchanged C f selected v u := by
    intro u v edge
    simp only [exchanged,symmetric u v edge,add_comm (C u) (C v)]
  constructor
  · rintro ⟨D,initial,edges⟩
    exact (integrates_iff connected root (C root) _ sym).mp ⟨D,initial,edges⟩
  · intro closed
    obtain ⟨c,initial,edges⟩ := (integrates_iff connected root (C root) _ sym).mpr closed
    let D : G.Coloring Color := .mk c (by
      intro u v edge eq
      have bad : c u + c v = 0 := Color.add_eq_zero_iff.mpr eq
      rw [edges u v edge] at bad
      exact exchanged_nonzero C f selected safe edge bad)
    exact ⟨D,initial,edges⟩

/-- Every reconstructed colour differs from the original by this same
displacement or by zero; independent colour choices are not introduced. -/
theorem pointwise_translation (connected : G.Connected) (root : V)
    (C D : G.Coloring Color) (f : Color) (selected : V → V → Bool)
    (initial : D root = C root)
    (edges : ∀ u v, G.Adj u v → D u + D v = exchanged C f selected u v) :
    ∀ v, D v = C v ∨ D v = C v + f := by
  intro v
  have h := difference_along C D f selected edges
    (connected.preconnected root v).some
    (Or.inl (by simp only [initial,Color.add_self]))
  rcases h with h | h
  · exact Or.inl (Color.add_eq_zero_iff.mp h)
  · apply Or.inr
    have eq := congrArg (fun x => x + C v) h
    simpa [add_assoc,add_comm f (C v)] using eq

private def firstValue (f a b : Color) : Color := if a = 0 ∨ a = f then b else a

private def secondPair : Color → Color × Color
  | .c0 => (.c0,.c0)
  | .c1 => (.c2,.c3)
  | .c2 => (.c1,.c3)
  | .c3 => (.c1,.c2)

private theorem first_proper : ∀ f a b c d : Color,
    a ≠ b → c ≠ d → (c = a ∨ c = a+f) → (d = b ∨ d = b+f) →
      firstValue f a c ≠ firstValue f b d := by
  intro f
  cases f <;> decide +kernel

private theorem first_pair : ∀ f a b : Color, b = a ∨ b = a+f →
    firstValue f a b = a ∨ firstValue f a b = Equiv.swap 0 f a := by
  decide +kernel

private theorem second_pair : ∀ f a b : Color, b = a ∨ b = a+f →
    b = firstValue f a b ∨
      b = Equiv.swap (secondPair f).1 (secondPair f).2 (firstValue f a b) := by
  decide +kernel

/-- The two complementary colour pairs are decomposed into their actual
components. The same proper target field is retained throughout. -/
theorem physical_of_translation [Finite V] (C D : G.Coloring Color) (f : Color)
    (pointwise : ∀ v, D v = C v ∨ D v = C v + f) : Nonempty (History C D) := by
  let _ : Fintype V := Fintype.ofFinite V
  let middle : G.Coloring Color := .mk (fun v => firstValue f (C v) (D v)) (by
    intro u v edge
    exact first_proper f (C u) (C v) (D u) (D v)
      (C.valid edge) (D.valid edge) (pointwise u) (pointwise v))
  have first : middle ∈ G.KempeClosure C :=
    C.mem_kempeClosure_of_pointwise_swap middle 0 f
      (fun v => first_pair f (C v) (D v) (pointwise v))
  have second : D ∈ G.KempeClosure middle :=
    middle.mem_kempeClosure_of_pointwise_swap D (secondPair f).1 (secondPair f).2
      (fun v => second_pair f (C v) (D v) (pointwise v))
  exact nonempty_history_iff.mpr (first.trans second)

/-- Closed-walk compatibility supplies a complete field and a finite
physical history. No successful boundary assignment is an input. -/
theorem physical_exchange [Finite V] (connected : G.Connected) (root : V)
    (C : G.Coloring Color) (f : Color) (selected : V → V → Bool)
    (symmetric : ∀ u v, G.Adj u v → selected u v = selected v u)
    (safe : ∀ u v, G.Adj u v → selected u v = true → C u + C v ≠ f)
    (closed : Closed (G := G) (exchanged C f selected)) :
    ∃ D : G.Coloring Color, Nonempty (History C D) ∧ D root = C root ∧
      ∀ u v, G.Adj u v → D u + D v = exchanged C f selected u v := by
  obtain ⟨D,initial,edges⟩ :=
    (colouring_iff connected root C f selected symmetric safe).mpr closed
  exact ⟨D,physical_of_translation C D f
    (pointwise_translation connected root C D f selected initial edges),initial,edges⟩

/-- The parity of the selected edges of a walk, with multiplicity. -/
def parity (selected : V → V → Bool) {u v : V} : G.Walk u v → Bool
  | .nil => false
  | @Walk.cons _ _ u v _ _ rest => selected u v ^^ parity selected rest

private theorem integral_add (a b : V → V → Color) {u v : V} (p : G.Walk u v) :
    integral (fun x y => a x y + b x y) p = integral a p + integral b p := by
  induction p with
  | nil => simp
  | cons edge rest ih => simp [ih,add_assoc,add_left_comm]

private theorem integral_mask (f : Color) (selected : V → V → Bool)
    {u v : V} (p : G.Walk u v) :
    integral (fun x y => if selected x y then f else 0) p =
      if parity selected p then f else 0 := by
  induction p with
  | nil => rfl
  | @cons u v w edge rest ih =>
    simp only [integral_cons,parity,ih]
    have bit : ∀ a b : Bool, ((if a then f else 0) + if b then f else 0) =
        if a ^^ b then f else 0 := by
      intro a b
      cases a <;> cases b <;> simp
    exact bit _ _

theorem integral_exchanged (C : G.Coloring Color) (f : Color)
    (selected : V → V → Bool) {u v : V} (p : G.Walk u v) :
    integral (exchanged C f selected) p =
      C u + C v + if parity selected p then f else 0 := by
  unfold exchanged
  rw [integral_add,integral_gradient,integral_mask]

/-- Every hole must be accounted for: an even outer boundary alone is
insufficient when another closed walk has odd selected-edge parity. -/
theorem closed_iff_even (C : G.Coloring Color) (f : Color) (nonzero : f ≠ 0)
    (selected : V → V → Bool) :
    Closed (G := G) (exchanged C f selected) ↔
      ∀ u, ∀ p : G.Walk u u, parity selected p = false := by
  constructor
  · intro closed u p
    have zero := closed u p
    rw [integral_exchanged] at zero
    cases hp : parity selected p <;> simp_all
  · intro even u p
    rw [integral_exchanged,even u p]
    simp

theorem physical_exchange_of_even [Finite V] (connected : G.Connected) (root : V)
    (C : G.Coloring Color) (f : Color) (selected : V → V → Bool)
    (symmetric : ∀ u v, G.Adj u v → selected u v = selected v u)
    (safe : ∀ u v, G.Adj u v → selected u v = true → C u + C v ≠ f)
    (even : ∀ u, ∀ p : G.Walk u u, parity selected p = false) :
    ∃ D : G.Coloring Color, Nonempty (History C D) ∧ D root = C root ∧
      ∀ u v, G.Adj u v → D u + D v = exchanged C f selected u v := by
  apply physical_exchange connected root C f selected symmetric safe
  intro u p
  rw [integral_exchanged,even u p]
  simp

end FourColor.JointEdgeSwitch
