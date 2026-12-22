import MettapediaFourColor.AugmentPhase
import MettapediaFourColor.LocalRibbon
import MettapediaFourColor.LocalStitch

/-!
# Moving the two free ends across a region of the remainder

The cut is taken in the complement of the *whole* matching. Arbitrarily
many optional pairs may cross it. Only contacts on the cut in the
remainder can demand new pairs. An old pair at a contact must be
released by the change of phase. This gives an exact sign test on that
pair, irrespective of how much geometry lies between the contacts.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M : SimpleGraph V} {p q : V → F2} {S : V → Prop}

def contact (G M : SimpleGraph V) (S : V → Prop) : SimpleGraph V where
  Adj i j := (G \ M).Adj i j ∧ ¬(S i ↔ S j)
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun e => h.2 e.symm⟩⟩
  loopless := ⟨fun _ h => h.2 Iff.rfl⟩

theorem across_iff (s : State G M p) (S : V → Prop) :
    req G (reverseSide p S) \ M = contact G M S := by
  ext i j
  have t : ∀ a b : F2, a ≠ b → a + 1 = b := by decide +kernel
  change (G.Adj i j ∧ reverseSide p S i = reverseSide p S j) ∧ ¬ M.Adj i j ↔
    (G.Adj i j ∧ ¬ M.Adj i j) ∧ ¬(S i ↔ S j)
  by_cases a : G.Adj i j
  · by_cases b : M.Adj i j
    · simp [b]
    have d := s.signs a b
    by_cases h : S i <;> by_cases k : S j <;>
      simp [a,b,reverseSide,h,k,t _ _ d,t _ _ d.symm,d,d.symm]
  simp [a]

def PortRule (G M : SimpleGraph V) (p : V → F2) (S : V → Prop) :=
  PairingChange G (contact G M S) ∧
  ∀ i j k, (contact G M S).Adj i j → M.Adj i k → (p i = p k ↔ ¬ (S i ↔ S k))

theorem exchange_iff (s : State G M p) (S : V → Prop) :
    Good G (reverseSide p S) ↔ PortRule G M p S := by
  let q := reverseSide p S
  have hit {i j} : (contact G M S).Adj i j ↔ (req G q).Adj i j ∧ ¬M.Adj i j := by
    rw [← across_iff s]
    rfl
  have bit (i k) : q i ≠ q k ↔ (p i = p k ↔ ¬ (S i ↔ S k)) := by
    have t : ∀ a b : F2, a ≠ b → a + 1 = b := by decide +kernel
    by_cases d : p i = p k
    · by_cases u : S i <;> by_cases v : S k <;> simp [q,reverseSide,u,v,d]
    by_cases u : S i <;> by_cases v : S k <;>
      simp [q,reverseSide,u,v,t _ _ d,t _ _ (Ne.symm d),d,Ne.symm d]
  constructor
  · intro h
    refine ⟨⟨fun _ _ e => e.1.1,fun _ _ _ a b => h.unique (hit.mp a).1 (hit.mp b).1⟩,?_⟩
    intro i j k e m
    exact (bit i k).mp fun z => (hit.mp e).2 ((h.unique (hit.mp e).1 ⟨s.sub m,z⟩).symm ▸ m)
  rintro ⟨a,b⟩
  refine ⟨fun _ _ e => e.1,?_⟩
  intro i j k l r
  by_cases x : M.Adj i j
  · by_cases y : M.Adj i k
    · exact s.unique x y
    exact ((bit i j).mpr (b i k j (hit.mpr ⟨r,y⟩) x) l.2).elim
  by_cases y : M.Adj i k
  · exact ((bit i k).mpr (b i j k (hit.mpr ⟨l,x⟩) y) r.2).elim
  exact a.unique (hit.mpr ⟨l,x⟩) (hit.mpr ⟨r,y⟩)

variable [Fintype V]

private def pool (M : SimpleGraph V) := M.edgeFinset
private theorem in_pool {M : SimpleGraph V} {i j : V} :
    s(i,j) ∈ pool M ↔ M.Adj i j := mem_edgeFinset

theorem contact_edits (s : State G M p) (t : Good G q)
    (e : ∀ i j, (req G q).Adj i j → ¬M.Adj i j → Free M i ∨ Free M j) :
    Edits (2 * size (req G q \ M)) M (pad (req G q) M) := by
  classical
  let N := pad (req G q) M
  have a : N \ M = req G q \ M := by
    ext i j
    exact ⟨fun k => ⟨k.1.resolve_right (fun w => k.2 w.1),k.2⟩,fun k => ⟨.inl k.1,k.2⟩⟩
  have h := reimburse s t e
  have b := count (G := G) (M := M) ⟨s.sub,s.unique⟩
  have u := pad_state t (P := M) ⟨s.sub,s.unique⟩
  have c := count (G := G) (M := N) ⟨u.sub,u.unique⟩
  have d := delta M N
  change rank N ≤ rank M at h
  refine ⟨pool (M \ N) ∪ pool (N \ M),?_,?_⟩
  · apply (Finset.card_union_le _ _).trans
    change size (M \ N) + size (N \ M) ≤ _
    rw [← a]
    omega
  intro i j k
  exact Finset.mem_union.mpr (k.imp in_pool.mpr in_pool.mpr)

def Anchored (G M : SimpleGraph V) (S : V → Prop) :=
  ∀ i j, (contact G M S).Adj i j → Free M i ∨ Free M j

theorem Anchored.width (h : Anchored G M S) (a : PortRule G M p S) :
    size (contact G M S) ≤ rank M := by
  have pick (i : V) : ∃ t, ∀ j, (contact G M S).Adj i j → j = t := by
    by_cases b : Free (contact G M S) i
    · exact ⟨i,fun j e => (b _ e).elim⟩
    obtain ⟨j,r⟩ := not_forall_not.mp b
    exact ⟨j,fun _ e => a.1.unique e r⟩
  choose t ht using pick
  let F := Finset.univ.filter (Free M)
  have link {i j} (e : (contact G M S).Adj i j) (u : Free M i) :
      s(i,j) ∈ F.image (fun i => s(i,t i)) :=
    Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩,by rw [ht i j e]⟩
  refine (Finset.card_le_card (t := F.image fun i => s(i,t i))
    (s := pool (contact G M S)) ?_).trans Finset.card_image_le
  rintro ⟨i,j⟩ b
  have e := in_pool.mp b
  rcases h i j e with r|r
  · exact link e r
  simpa only [Sym2.eq_swap] using link e.symm r

theorem Anchored.step (h : Anchored G M S) (s : State G M p)
    (a : PortRule G M p S) :
    ∃ N, State G N (reverseSide p S) ∧ Compatible G M N p ∧ rank N ≤ rank M ∧
      Edits (2 * size (contact G M S)) M N := by
  have t := (exchange_iff s S).mpr a
  have cover (i j) (e : (req G (reverseSide p S)).Adj i j) (n : ¬ M.Adj i j) :
      Free M i ∨ Free M j := by
    apply h i j
    rw [← across_iff s S]
    exact ⟨e,n⟩
  have l := pad_state t (P := M) ⟨s.sub,s.unique⟩
  have d := contact_edits s t cover
  rw [across_iff s S] at d
  exact ⟨_,l,(exact_repair s ⟨l.sub,l.unique⟩).mpr ⟨_,l⟩,reimburse s t cover,d⟩

theorem Least.crossing (l : Least G p) (h : Anchored G M S)
    (s : State G M p) (r : rank M = deficit G p) (a : PortRule G M p S) :
    released G p (reverseSide p S) ≤ released G (reverseSide p S) p := by
  obtain ⟨_,t,_,e,_⟩ := h.step s a
  have u := Local.good t
  have c := l.tie _ u (le_antisymm ((minimum t).trans (e.trans_eq r)) (l.lower _ u))
  have b := delta (req G p) (req G (reverseSide p S))
  unfold released
  omega

end
end FourColor.Augment.Local
