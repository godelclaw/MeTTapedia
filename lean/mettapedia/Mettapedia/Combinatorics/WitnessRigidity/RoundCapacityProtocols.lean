import Mettapedia.Combinatorics.WitnessRigidity.RoundCapacityChanges

/-!
# Transcript preservation through adaptive rounds

The charge at a node may depend on all preceding replies. A shared
continuation may be used on multiple branches. The preservation statement
bounds the actual list of charges on a realizable path.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
open Finset Priced Disclosure
open scoped Classical

variable {X Y V W I : Type*} {n m k : ℕ}

/-- The extra slot at every round accounts for a final region of constant reply. -/
def capacity (b : List ℕ) := (b.map (· + 1)).prod

@[simp] theorem capacity_nil : capacity [] = 1 := rfl
@[simp] theorem capacity_cons (m : ℕ) (b : List ℕ) :
    capacity (m :: b) = (m + 1) * capacity b := rfl

theorem capacity_pos (b : List ℕ) : 0 < capacity b := by
  induction b with
  | nil => exact Nat.one_pos
  | cons m b ih => exact Nat.mul_pos (Nat.succ_pos _) ih

/-- A deterministic protocol. Each question chooses its own reply type. -/
inductive Protocol (X V : Type*) where
  | stop (v : V)
  | ask {R : Type} (m : ℕ) (q : X → R) (next : R → Protocol X V)

namespace Protocol

def path : Protocol X V → X → List ℕ
  | .stop _, _ => []
  | .ask m q next, x => m :: (next (q x)).path x

def output : Protocol X V → X → V
  | .stop v, _ => v
  | .ask _ q next, x => (next (q x)).output x

def agree : Protocol X V → X → X → Prop
  | .stop _, _, _ => True
  | .ask _ q next, x, y => q y = q x ∧ (next (q x)).agree x y

theorem same {p : Protocol X V} {x y : X} (h : p.agree x y) :
    p.path y = p.path x ∧ p.output y = p.output x := by
  induction p with
  | stop => exact ⟨rfl, rfl⟩
  | ask m q next ih =>
    rw [agree] at h
    obtain ⟨eq, out⟩ := ih (q x) h.2
    simp only [path, output, h.1, eq, out, and_self]

def Valid (B : Balls X) : Protocol X V → Prop
  | .stop _ => True
  | .ask m q next =>
    (∃ score, Falls B q score ∧ ∀ x, score x ≤ m) ∧ ∀ r, (next r).Valid B

/-- At each history only the inputs that reached it are compared. -/
def Local (B : Balls X) : Protocol X V → (X → Prop) → Prop
  | .stop _, _ => True
  | .ask m q next, U =>
    Limited (within B U) q m ∧ ∀ r, (next r).Local B (fun y => U y ∧ q y = r)

theorem Valid.localize {B : Balls X} {p : Protocol X V} (h : p.Valid B)
    (U : X → Prop) : p.Local B U := by
  induction p generalizing U with
  | stop => exact True.intro
  | ask m q next ih =>
    rw [Valid] at h
    obtain ⟨⟨score, drop, bound⟩, valid⟩ := h
    rw [Local]
    exact ⟨limited_iff.mpr ⟨score, fun _ _ _ hy => drop hy.1, bound⟩,
      fun r => ih r (valid r) _⟩

/-- Some realized transcript remains unchanged on a whole subball. -/
theorem stable_on {B : Balls X} {p : Protocol X V} {U : X → Prop} (h : p.Local B U)
    (x : X) (n : ℕ) (hu : ∀ y, B.near x n y → U y) :
    ∃ z, let k := n / capacity (p.path z)
         B.near x (n - k) z ∧ ∀ y, B.near z k y → p.agree z y := by
  induction p generalizing x n U with
  | stop v =>
    refine ⟨x, B.refl _ _, fun _ _ => ?_⟩
    exact True.intro
  | ask m q next ih =>
    rw [Local] at h
    obtain ⟨u, step, ans⟩ := restricted_subball h.1 x n hu
    obtain ⟨z, hz, ok⟩ := ih (q u) (h.2 _) u (n / (m + 1)) ans
    have same := (ans z (B.widen hz (Nat.sub_le _ _))).2
    refine ⟨z, ?_⟩
    simp only [path, same, capacity_cons, ← Nat.div_div_eq_div_mul]
    have h₁ := Nat.div_le_self n (m + 1)
    have h₂ := Nat.div_le_self (n / (m + 1)) (capacity ((next (q u)).path z))
    refine ⟨B.join step hz (by omega), fun y hy => ?_⟩
    rw [agree, same]
    exact ⟨(ans y (B.join hz hy (by omega))).2, ok y hy⟩

theorem stable {B : Balls X} {p : Protocol X V} (h : p.Valid B) (x : X) (n : ℕ) :
    ∃ z, let k := n / capacity (p.path z)
         B.near x (n - k) z ∧ ∀ y, B.near z k y → p.agree z y :=
  stable_on (h.localize (fun _ => True)) x n (fun _ _ => True.intro)

end Protocol

/-- If every point with strictly positive slack can spoil any fixed
answer in one move, some path has capacity strictly above the radius. -/
theorem hard_path_on {B : Balls X} {p : Protocol X V} {U : X → Prop} (h : p.Local B U)
    (x : X) (n : ℕ) (ok : X → V → Prop) (hu : ∀ y, B.near x n y → U y)
    (correct : ∀ y, B.near x n y → ok y (p.output y))
    (breaks : ∀ z i, i < n → B.near x i z → ∀ v, ∃ y, B.near z 1 y ∧ ¬ok y v) :
    ∃ z, B.near x n z ∧ n < capacity (p.path z) := by
  obtain ⟨z, hz, eq⟩ := Protocol.stable_on h x n hu
  refine ⟨z, B.widen hz (Nat.sub_le _ _), ?_⟩
  by_contra! le
  have pos := Nat.div_pos le (capacity_pos _)
  have := (capacity_pos (p.path z)).trans_le le
  obtain ⟨y, hy, bad⟩ := breaks z _ (by omega) hz
    (p.output z)
  have good := correct y (B.join hz hy (by omega))
  rw [(Protocol.same (eq y (B.widen hy pos))).2] at good
  exact bad good

theorem hard_path {B : Balls X} {p : Protocol X V} (h : p.Valid B)
    (x : X) (n : ℕ) (ok : X → V → Prop)
    (correct : ∀ y, B.near x n y → ok y (p.output y))
    (breaks : ∀ z i, i < n → B.near x i z → ∀ v, ∃ y, B.near z 1 y ∧ ¬ok y v) :
    ∃ z, B.near x n z ∧ n < capacity (p.path z) :=
  hard_path_on (h.localize (fun _ => True)) x n ok (fun _ _ => True.intro) correct breaks

end Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
