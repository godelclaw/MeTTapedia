import Mettapedia.Combinatorics.WitnessRigidity.BlockWires

/-!
# Budgets for outside occurrences and distinct inputs

Count outside occurrences by n and available binary sources
by m. The sources are allowed to be dependent. Independent
products of examples add both budgets.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

open Diagram

variable {T U : BlockTree} {D E : Diagram} {a b : Bool}
variable {X : Type*} {p : X → D.Out} {q : X → E.Out}
  {W U' : Set X} {A B C : Set (X → Bool)}
  {i : D.Live} {j : E.Live}
variable {V Y : Finset (X → Bool)} {m n : ℕ}
variable {m' n' : ℕ} {s : Bool}

def Available (T : BlockTree) (n m : ℕ) (s : Bool) :=
  ∃ (X : Type) (D : Diagram) (p : X → D.Out) (V : Finset (X → Bool)),
    Induces D T ∧ Wired D p V ∧ D.n ≤ n ∧ V.card ≤ m ∧
    ∀ z, (z = .inl true → s = true) → ∃ x, D.cut (p x) = z

theorem Formula.by_wires (t : Formula D) (x y : D.Out)
    (e : ∀ f, Wire D f → f x = f y) : x = y := by
  induction t with
  | inner => rfl
  | outer s => exact e id (literal_wire s)
  | node a _ _ l r =>
    exact Prod.ext (l _ _ (fun _ h => e _ (h.left a _)))
      (r _ _ (fun _ h => e _ (h.right a _)))

theorem Wired.information (h : Wired D p V) (t : Formula D)
    (all : Function.Surjective (D.cut ∘ p)) : D.c + 1 ≤ V.card := by
  have read : ∀ x y, Agree (↑V : Set (X → Bool)) x y → D.cut (p x) = D.cut (p y) := by
    intro x y g
    apply congrArg D.cut
    apply t.by_wires
    intro f k
    rcases h f k with c|⟨u,m,b⟩
    · exact c x y
    exact b x y (g u m)
  apply Probes.card (W := Set.univ)
  apply many_probes (fun x => D.cut (p x)) read univ
  · intro z _
    obtain ⟨x,e⟩ := all z
    exact ⟨x,Set.mem_univ _,e⟩
  rw [card_univ,t.code_card]
  omega

theorem Available.lower (h : Available T n m true) :
    T.size + T.extra ≤ n ∧ T.size + 1 ≤ m ∧ 2*(T.size + T.extra) ≤ n+m := by
  obtain ⟨X,D,p,V,t,w,d,v,e⟩ := h
  have r : Function.Surjective (D.cut ∘ p) := fun z => e z (fun _ => rfl)
  have f : D.Full := fun z => by
    obtain ⟨x,g⟩ := r z
    exact ⟨p x,g⟩
  have k := w.information t.formula r
  rw [t.size] at k
  exact ⟨(t.lower f).trans d,k.trans v,(t.exchange w r).trans (Nat.add_le_add d v)⟩

theorem Available.increase (h : Available T n m s) (d : n ≤ n') (v : m ≤ m') :
    Available T n' m' s := by
  obtain ⟨X,D,p,V,t,w,x,y,e⟩ := h
  exact ⟨X,D,p,V,t,w,x.trans d,y.trans v,e⟩

theorem Available.join (l : Available T n m true) (r : Available U n' m' s) :
    Available (.fork true T U) (n+n') (m+m') true := by
  classical
  obtain ⟨X,D,p,V,t,w,d,v,f⟩ := l
  obtain ⟨Y,E,q,H,u,z,e,k,g⟩ := r
  let L : Finset (X × Y → Bool) := V.image fun a => a ∘ Prod.fst
  let R : Finset (X × Y → Bool) := H.image fun a => a ∘ Prod.snd
  have l' : Wired D (p ∘ Prod.fst) (L ∪ R) := w.reindex _ fun a ha =>
    mem_union_left _ (mem_image.mpr ⟨a,ha,rfl⟩)
  have r' : Wired E (q ∘ Prod.snd) (L ∪ R) := z.reindex _ fun a ha =>
    mem_union_right _ (mem_image.mpr ⟨a,ha,rfl⟩)
  refine ⟨X × Y,_,_,_,.branch true t u,l'.join r' t.formula u.formula true,
    Nat.add_le_add d e,(card_union_le L R).trans
      (Nat.add_le_add (card_image_le.trans v) (card_image_le.trans k)),?_⟩
  have full (b) := f b (fun _ => rfl)
  obtain ⟨y,hy⟩ := g (.inl false) (by simp)
  rintro (b|i|j|⟨i,j⟩) _
  · obtain ⟨x,hx⟩ := full (.inl b)
    exact ⟨(x,y),by cases b <;> simp [node,pairedOut,hx,hy,step,gate]⟩
  · obtain ⟨x,hx⟩ := full (.inr i)
    exact ⟨(x,y),(left_iff (x := D.cut (p x)) (y := E.cut (q y)) i).mpr ⟨hx,hy⟩⟩
  · obtain ⟨x,hx⟩ := full (.inl false)
    obtain ⟨v,hv⟩ := g (.inr j) (by simp)
    exact ⟨(x,v),(right_iff (x := D.cut (p x)) (y := E.cut (q v)) j).mpr ⟨hx,hv⟩⟩
  obtain ⟨x,hx⟩ := full (.inr i)
  obtain ⟨v,hv⟩ := g (.inr j) (by simp)
  exact ⟨(x,v),(pair_iff (x := D.cut (p x)) (y := E.cut (q v)) i j).mpr ⟨hx,hv⟩⟩

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
