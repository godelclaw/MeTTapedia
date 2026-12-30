import MettapediaFourColor.HexTurnForest
import Mathlib.Data.Fintype.BigOperators

/-!
# Opposite diagonals on a closed collection of hexagons

The three sites on one side and the three on the other are indexed
opposite one another. Each side gives three binary differences. If a
transversal of differences can be set freely on one side, then the
opposite transversal has only constant kernel on the other side.
-/
namespace FourColor.HexTurn
open Finset Mettapedia.GraphTheory.FourColor
noncomputable section

def rimSum {A B : Type} (f : A → B → F2) (a : Fin 3 → A) (b : Fin 3 → B) :=
  f (a 0) (b 1) + f (a 0) (b 2) + f (a 1) (b 0) + f (a 1) (b 2) +
    f (a 2) (b 0) + f (a 2) (b 1)

private theorem test :
    ∀ x y : Fin 3 → F2, ∀ k, gap y k = 0 →
      rimSum (· * ·) x y = gap x k * gap y (step k) := by
  intro x y k
  fin_cases k <;> simp only [rimSum, gap, step] <;> intro e
  · have u : y 0 = y 1 := add_right_cancel (e.trans (zmod2_add_self _).symm)
    change _ = (x 0 + x 1) * (y 1 + y 2)
    rw [u]
    ring_nf
    simp
  · have u : y 1 = y 2 := add_right_cancel (e.trans (zmod2_add_self _).symm)
    change _ = (x 1 + x 2) * (y 2 + y 0)
    rw [u]
    ring_nf
    simp
  · have u : y 2 = y 0 := add_right_cancel (e.trans (zmod2_add_self _).symm)
    change _ = (x 2 + x 0) * (y 0 + y 1)
    rw [u]
    ring_nf
    simp

private theorem complete (y : Fin 3 → F2) (k : Fin 3) (e : gap y k = 0)
    (f : gap y (step k) = 0) : ∀ t, gap y t = 0 := by
  have all : gap y 0 + gap y 1 + gap y 2 = 0 := by
    change y 0 + y 1 + (y 1 + y 2) + (y 2 + y 0) = 0
    rw [show y 0 + y 1 + (y 1 + y 2) + (y 2 + y 0) =
      (y 0 + y 0) + (y 1 + y 1) + (y 2 + y 2) by abel]
    simp
  intro t
  fin_cases k
  · change gap y 0 = 0 at e
    change gap y 1 = 0 at f
    simp only [e,f,zero_add] at all
    fin_cases t <;> assumption
  · change gap y 1 = 0 at e
    change gap y 2 = 0 at f
    simp only [e,f,add_zero] at all
    fin_cases t <;> assumption
  change gap y 2 = 0 at e
  change gap y 0 = 0 at f
  simp only [e,f,zero_add,add_zero] at all
  fin_cases t <;> assumption

variable {I A B : Type} [Fintype I] {a : I → Fin 3 → A} {b : I → Fin 3 → B}
  {k : I → Fin 3}

/-- Summing over the six boundary edges counts each edge evenly. -/
def Closed (a : I → Fin 3 → A) (b : I → Fin 3 → B) :=
  ∀ f : A → B → F2, ∑ i, rimSum f (a i) (b i) = 0

/-- Connectivity of the B corners through the faces. -/
def Tied (b : I → Fin 3 → B) :=
  ∀ M : B → Prop, (∀ i t, M (b i t) → M (b i (step t))) → ∀ u v, M u → M v

theorem Closed.vanish (p : Closed a b) (free : Free univ a k)
    (y : B → F2) (zero : ∀ i, eval b y i (k i) = 0) :
    ∀ i t, eval b y i t = 0 := by
  classical
  intro i
  obtain ⟨x,h⟩ := free (fun j => if i = j then 1 else 0)
  have f := p (fun u v => x u * y v)
  have eq (j : I) : rimSum (fun u v => x u * y v) (a j) (b j) =
      (if i = j then 1 else 0) * eval b y j (step (k j)) := by
    rw [← h j (mem_univ _)]
    exact test (x ∘ a j) (y ∘ b j) (k j) (zero j)
  simp_rw [eq,ite_mul,one_mul,zero_mul] at f
  simp only [sum_ite_eq, mem_univ, ite_true] at f
  exact complete _ (k i) (zero i) f

theorem Closed.kernel (p : Closed a b) (free : Free univ a k) (tied : Tied b)
    (y : B → F2) (zero : ∀ i, eval b y i (k i) = 0) :
    ∀ u v, y u = y v := by
  intro u v
  apply tied (fun s => y u = y s) _ u v rfl
  intro i t e
  exact e.trans (add_right_cancel
    ((p.vanish free y zero i t).trans (zmod2_add_self _).symm))

theorem Closed.dual [Fintype B] (p : Closed a b) (free : Free univ a k)
    (tied : Tied b) (size : Fintype.card B = Fintype.card I + 1) :
    Free univ b k := by
  classical
  obtain ⟨r⟩ : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  let code (y : B → F2) : (I → F2) × F2 := (fun i => eval b y i (k i), y r)
  have inj : Function.Injective code := by
    intro x y h
    obtain ⟨e,g⟩ := Prod.mk.inj h
    have z : ∀ i, eval b (fun v => x v + y v) i (k i) = 0 := by
      intro i
      rw [show eval b (fun v => x v + y v) i (k i) = eval b x i (k i) +
        eval b y i (k i) by simp only [eval,gap,Function.comp_apply]; abel]
      exact (congrArg (· + eval b y i (k i)) (congrFun e i)).trans (zmod2_add_self _)
    funext v
    apply add_right_cancel (b := y v)
    exact (p.kernel free tied _ z v r).trans (by rw [g, zmod2_add_self,zmod2_add_self])
  have card : Fintype.card (B → F2) = Fintype.card ((I → F2) × F2) := by
    simp [Fintype.card_prod,size,pow_succ]
  intro d
  obtain ⟨y,e⟩ := ((Fintype.bijective_iff_injective_and_card code).mpr
    ⟨inj,card⟩).2 (d,0)
  exact ⟨y,fun i _ => congrFun (congrArg Prod.fst e) i⟩

end
end FourColor.HexTurn
