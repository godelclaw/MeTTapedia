import MettapediaFourColor.LocalPortPackTrace

/-!
# Sending any number of vacancies through sevens

One request applies with *any* other sites still empty. Consequently the
same composition rule works at all three degrees and for inward stars.
An earlier request may change the choice of exit at a later seven.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

variable {a c : Finset W} [DecidableEq W]

/-- Every least field with a vacancy at x can move it to the indicated set.
All other vacancies in the field stay in place. -/
def Directs (G : SimpleGraph W) (s a : Finset W) (x : W) :=
  ∀ ⦃u : Finset W⦄ ⦃p q : W → Ink⦄, Best G s p (Insert.insert x u) q → x ∉ u →
    ∃ h ∈ a, Brings G s u p q h

theorem Directs.here (m : x ∈ a) : Directs G s a x :=
  fun _ _ _ e out => ⟨x,m,out,_,.refl,e⟩

theorem Directs.bind (l : Directs G s a x) (next : ∀ i ∈ a, Directs G s c i) :
    Directs G s c x := by
  intro u p q b out
  obtain ⟨j,m,n,r,v,h⟩ := l b out
  obtain ⟨i,k,d,w,f,g⟩ := next j m h n
  exact ⟨i,k,d,w,v.trans f,g⟩

variable [G.LocallyFinite] [Finite W]

theorem Best.direct (b : Best G s p t q) (a : W → Finset W)
    (plans : ∀ i ∈ t, Directs G s (a i) i) :
    ∃ f : W → W, Set.InjOn f (↑t : Set W) ∧ (∀ i ∈ t, f i ∈ a i) ∧
    ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧ Best G s p (t.image f) r := by
  have b' : Best G s p (t ∪ ∅) q := by simpa
  obtain ⟨f,v,r,w,h⟩ := b'.deliverBy (by simp) a fun i m _ _ e out => plans i m e out
  rw [Finset.union_empty] at h
  exact ⟨f,Finset.card_image_iff.mp (b.same_size h).symm,v,r,w,h⟩

theorem direct_to (plans : ∀ i ∈ s, Directs G s a i)
    (ok : Vertex.Proper (erase G (· ∈ s)) p) :
    ∃ t ⊆ a, ∃ q, Best G s p t q := by
  obtain ⟨u,z,b⟩ := best ok
  obtain ⟨_,_,m,_,_,e⟩ := b.direct (fun _ => a) (fun i h => plans i (b.sub h))
  exact ⟨_,Finset.image_subset_iff.mpr m,_,e⟩


theorem Pull.direct (l : Pull G s a x) (d : Triple.Atlas R) : Directs G s a x :=
  fun _ _ _ b out => b.pull out d l

theorem Guide.direct (l : Guide G s a x) (d : Triple.Atlas R)
    (cuts : StarCuts d.geo) : Directs G s a x :=
  fun _ _ _ b out => b.guide out d cuts l

open Packs

theorem Directs.seven (d : Triple.Atlas R) (cut : SevenCuts R)
    {r : Fin 7 → W} (rim : RimAt R x r) {i j : Fin 7} (e : Heptagon.Spread i j)
    (targets : ∀ k, k = 0 ∨ k = i ∨ k = j → r k ∈ s ∧ Directs G s a (r k)) :
    Directs G s a x := by
  intro u p q b out
  obtain ⟨k,h,w,l,ok⟩ := seven_send d cut rim e (Finset.mem_insert_self _ _) b.ok
  obtain ⟨inside,next⟩ := targets k h
  rw [Finset.insert_comm,Finset.erase_insert (by simp [(rim.spoke k).ne,out])] at ok
  have inc : Insert.insert (r k) u ⊆ s :=
    Finset.insert_subset inside ((Finset.subset_insert _ _).trans b.sub)
  have least := b.least _ inc _ (b.keep l) ok
  rw [Finset.card_insert_of_notMem out] at least
  have hy : r k ∉ u := by
    intro m
    rw [Finset.insert_eq_of_mem m] at least
    omega
  have w' : Best G s p (Insert.insert (r k) u) w := by
    refine ⟨inc,b.keep l,ok,fun v mv z vz good => ?_⟩
    rw [Finset.card_insert_of_notMem hy,← Finset.card_insert_of_notMem out]
    exact b.least _ mv z vz good
  obtain ⟨v,m,n,y,f,g⟩ := next w' hy
  exact ⟨v,m,n,y,(reopen_route b.sub b.ok l).trans f,g⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
