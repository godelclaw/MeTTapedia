import MettapediaFourColor.LocalPortMinoritySweep

/-!
# Words with no colour available for a single conflict
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Board

variable {r : ℕ}

def letter : Fin 4 → Ink := ![(0,0),(1,0),(0,1),(1,1)]
theorem onto : Function.Surjective letter := by decide +kernel

def name (k : Fin 4) (i : Pos r) :=
  (if (letter k).1 = 1 then left i else drop r (left i)) &&&
    (if (letter k).2 = 1 then right i else drop r (right i))

@[simp] theorem lit_name (x : Row r) (k : Fin 4) (i : Pos r) :
    Lit x (name k i) ↔ row x i = letter k := by
  simp only [name,lit_and,apply_ite (Lit x),lit_left,lit_right,lit_drop]
  exact (show ∀ u v : Ink,
    ((if v.1 = 1 then u.1 = 1 else ¬u.1 = 1) ∧
     (if v.2 = 1 then u.2 = 1 else ¬u.2 = 1)) ↔ u = v by decide +kernel) _ _

def double (r : ℕ) :=
  every r fun k : Fin 4 => someAt fun i : Pos r => name k i &&&
    someAt fun j : Pos r => if i = j then 0 else name k j

def Many {n : ℕ} (w : Word n) := ∀ c, ∃ i j, i ≠ j ∧ w i = c ∧ w j = c

@[simp] theorem lit_double (x : Row r) :
    Lit x (double r) ↔ Many (row x) := by
  rw [double,lit_every]
  constructor
  · intro h c
    obtain ⟨k,rfl⟩ := onto c
    obtain ⟨i,e⟩ := (lit_some _ _).mp (h k)
    rw [lit_and,lit_name,lit_some] at e
    obtain ⟨hi,j,hj⟩ := e
    by_cases same : i = j
    · simp [same] at hj
    rw [ite_eq_right same,lit_name] at hj
    exact ⟨i,j,same,hi,hj⟩
  intro h k
  obtain ⟨i,j,ne,hi,hj⟩ := h (letter k)
  apply (lit_some _ _).mpr
  refine ⟨i,?_⟩
  rw [lit_and,lit_name,lit_some]
  refine ⟨hi,j,?_⟩
  rwa [ite_eq_right ne,lit_name]

theorem many_rename {n : ℕ} (e : Equiv.Perm Ink) (w : Word n) :
    Many (e ∘ w) ↔ Many w := by
  constructor
  · intro h c
    obtain ⟨i,j,ne,p,q⟩ := h (e c)
    exact ⟨i,j,ne,e.injective p,e.injective q⟩
  intro h c
  obtain ⟨b,rfl⟩ := e.surjective c
  obtain ⟨i,j,ne,p,q⟩ := h b
  exact ⟨i,j,ne,congrArg e p,congrArg e q⟩

def same (v : Word (r + 1)) := every r fun i : Pos r => every r fun j : Pos r =>
  if v i = v j then drop r (separate i j) else separate i j

theorem lit_same (x : Row r) (v : Word (r + 1)) :
    Lit x (same v) ↔ ∀ i j, v i = v j ↔ row x i = row x j := by
  simp only [same,lit_every,apply_ite (Lit x),lit_drop,lit_separate,not_not]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  by_cases eq : v i = v j <;> simp [eq]

theorem same_perm {n : ℕ} {u v : Word n} (full : Function.Surjective v)
    (h : ∀ i j, v i = v j ↔ u i = u j) : ∃ f : Equiv.Perm Ink, u = f ∘ v := by
  let g := Function.surjInv full
  have inv : ∀ c, v (g c) = c := Function.surjInv_eq full
  let f := u ∘ g
  have inj : Function.Injective f := by
    intro a b eq
    simpa only [inv] using (h _ _).mpr (show u (g a) = u (g b) from eq)
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩
  refine ⟨Equiv.ofBijective f bij,?_⟩
  funext i
  exact (h i (g (v i))).mp (inv _).symm

end Board

end
end FourColor.Augment.Local.Port.Dual.Minority
