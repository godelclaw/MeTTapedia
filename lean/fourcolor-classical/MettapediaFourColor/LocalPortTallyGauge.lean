import MettapediaFourColor.LocalPortTallyOrder

/-!
# Counting the rotations, colour names and the isolated site
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}


abbrev Label := Fin 5 × Equiv.Perm Ink × Ink

def key (S : Finset (W → Ink)) (x : W) (z : Fin 5 → W) (a b c d : Ink)
    (u : Label) := rows S x (start z u.1) (u.2.1 a) (u.2.1 b) (u.2.1 c) (u.2.1 d) u.2.2

theorem key_names (m : Names a b c d) (r : Equiv.Perm Ink) :
    Names (r a) (r b) (r c) (r d) := by
  have f {i j : Ink} := @Function.Injective.ne _ _ _ r.injective i j
  exact ⟨f m.ab,f m.ac,f m.ad,f m.bc,f m.bd,f m.cd⟩

theorem cover (l : Locked G x z S) (hp : p ∈ S) (m : Names a b c d) :
    ∃ u, p ∈ key S x z a b c d u := by
  obtain ⟨i,h⟩ := duplicate l hp
  have y := describe (l.start i) hp (by simpa [start] using h)
  obtain ⟨r,s,t,v,w⟩ := permute m y.toNames
  refine ⟨(i,r,p x),mem_rows.mpr ⟨hp,rfl,?_⟩⟩
  simp only [s,t,v,w]
  exact y

theorem apart (m : Names a b c d) {u v : Label}
    (hu : p ∈ key S x z a b c d u) (hv : p ∈ key S x z a b c d v) : u = v := by
  rcases u with ⟨i,r,t⟩
  rcases v with ⟨j,s,w⟩
  obtain ⟨_,ut,m1⟩ := mem_rows.mp hu
  obtain ⟨_,uw,m2⟩ := mem_rows.mp hv
  have e : i = j := agree m1 (j := j) (by
    have q := m2.first.trans m2.second.symm
    simpa [start] using q)
  subst j
  have n : r = s := by
    ext1 f
    rcases m.cover f with rfl|rfl|rfl|rfl
    exacts [m1.first.symm.trans m2.first,m1.gap.symm.trans m2.gap,
      m1.left.symm.trans m2.left,m1.right.symm.trans m2.right]
  rw [n,show t = w from ut.symm.trans uw]

theorem partition (l : Locked G x z S) (m : Names a b c d) :
    S.card = ∑ u, (key S x z a b c d u).card := by
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun y _ => y.2) ?_ ?_ ?_
  · intro y h
    exact (mem_rows.mp (Finset.mem_sigma.mp h).2).1
  · rintro ⟨i,p⟩ h ⟨j,q⟩ k r
    change p = q at r
    subst q
    have e : i = j := apart m (Finset.mem_sigma.mp h).2 (Finset.mem_sigma.mp k).2
    rw [e]
  intro p h
  obtain ⟨u,n⟩ := cover l h m
  exact ⟨⟨u,p⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,n⟩,rfl⟩

theorem label_count : Fintype.card Label = 480 := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_perm,show Fintype.card Ink = 4 by decide]
  rfl

end
end FourColor.Augment.Local.Port.Vertex.Tally
